"""Unit and end-to-end verification tests for frameworks/linalg/."""
from __future__ import annotations

from dataclasses import replace
import json
from pathlib import Path
import re
import subprocess
import sys
import unittest

LINALG_ROOT = Path(__file__).resolve().parents[1]
_IS_MONOREPO = (
    len(LINALG_ROOT.parents) > 1
    and LINALG_ROOT.parent.name == "frameworks"
    and (LINALG_ROOT.parents[1] / "scripts" / "project.py").is_file()
)
RUNS_BASE = (LINALG_ROOT.parents[1] / ".local/runs/linalg") if _IS_MONOREPO else (LINALG_ROOT / ".local/runs/linalg")
if str(LINALG_ROOT) not in sys.path:
    sys.path.insert(0, str(LINALG_ROOT))

from frontend.package import bind_ascend_launch_args, load_case  # noqa: E402
from frontend.parser import UnsupportedMLIRError, parse_linalg_mlir  # noqa: E402
from python.evaluator import eval_kernel_side, screen_case  # noqa: E402
from python.lean_emitter import _build_var_map, emit_kernel_def  # noqa: E402
from tools.verify_demo import main as verify_demo_main  # noqa: E402


class TestLinalgFrontendAndScreener(unittest.TestCase):
    def test_parse_all_flagos_ascend_cases_and_attrs(self) -> None:
        case_dirs = sorted(p.parent for p in (LINALG_ROOT / "cases").glob("*/case.json"))
        self.assertEqual(len(case_dirs), 9)
        for cdir in case_dirs:
            pkg = load_case(cdir)
            self.assertEqual(pkg.mode, "pair")
            sides = [s for s in (pkg.before, pkg.after) if s is not None]
            self.assertEqual(len(sides), 2)
            for side in sides:
                self.assertEqual(side.kernel.attrs.sync_block_lock_arg_idx, 0)
                self.assertEqual(side.kernel.attrs.workspace_arg_idx, 1)
                self.assertEqual(side.kernel.attrs.mix_mode, "aiv")
                self.assertEqual(side.kernel.attrs.parallel_mode, "simd")
                self.assertIn("func", side.kernel.dialects_used)
                self.assertIn("memref", side.kernel.dialects_used)
                bound = bind_ascend_launch_args(side, side.grid, [0, 0, 0])
                self.assertIn("%arg0", bound)
                self.assertIn("%arg1", bound)

    def test_reject_unknown_dialect_op(self) -> None:
        bad_mlir = """module {
  func.func @bad(%arg0: memref<?xi8>) {
    hivm.unknown_custom_op %arg0 : memref<?xi8>
    return
  }
}
"""
        with self.assertRaises(UnsupportedMLIRError):
            parse_linalg_mlir(bad_mlir)

    def test_screener_equiv_add_abs_sub(self) -> None:
        for cid in ("flagos_flaggems_add", "flagos_flaggems_abs", "flagos_flaggems_sub", "flagos_loop_tiled_add"):
            pkg = load_case(LINALG_ROOT / "cases" / cid)
            res = screen_case(pkg)
            self.assertEqual(res["verdict"], "SAFE_AND_EQUIVALENT")
            self.assertIsNone(res["counterexample"])

    def test_screener_loop_reduce_max_nan_vs_finite(self) -> None:
        pkg = load_case(LINALG_ROOT / "cases" / "flagos_loop_reduce_max")
        res = screen_case(pkg)
        self.assertEqual(res["verdict"], "COUNTEREXAMPLE_OUTPUT_DIFF")
        cx = res["counterexample"]
        self.assertIsNotNone(cx)
        self.assertEqual(cx["probe"], "special_nan")
        finite_probes = [p for p in res["probes"] if p["probe"] != "special_nan"]
        self.assertTrue(finite_probes and all(p["equal"] for p in finite_probes))

    def test_screener_multicore_race_bug_detected(self) -> None:
        pkg = load_case(LINALG_ROOT / "cases" / "flagos_multicore_race_bug")
        res = screen_case(pkg)
        self.assertEqual(res["verdict"], "DATA_RACE")
        self.assertIsNone(res["before_error"])
        self.assertIsNotNone(res["after_error"])
        self.assertIn("data race", res["after_error"])

    def test_screener_clamp_nan_counterexample_vs_finite_equiv(self) -> None:
        pkg = load_case(LINALG_ROOT / "cases" / "flagos_flaggems_clamp")
        res = screen_case(pkg)
        self.assertEqual(res["verdict"], "COUNTEREXAMPLE_OUTPUT_DIFF")
        cx = res["counterexample"]
        self.assertIsNotNone(cx)
        self.assertEqual(cx["probe"], "special_nan")
        self.assertEqual(cx["before_out"][0], "nan")
        self.assertEqual(cx["after_out"][0], "-0.5")
        finite_probes = [p for p in res["probes"] if p["probe"] != "special_nan"]
        self.assertTrue(all(p["equal"] for p in finite_probes))

    def test_screener_diag_pair_and_oob_bug(self) -> None:
        pkg = load_case(LINALG_ROOT / "cases" / "flagos_ascend_diag")
        res = screen_case(pkg)
        self.assertEqual(res["verdict"], "SAFE_AND_EQUIVALENT")
        self.assertIsNone(res["counterexample"])

        oob_pkg = load_case(LINALG_ROOT / "cases" / "flagos_ascend_diag_oob_bug")
        oob_res = screen_case(oob_pkg)
        self.assertEqual(oob_res["verdict"], "BOUNDS_VIOLATION")
        self.assertIsNone(oob_res["before_error"])
        self.assertIsNotNone(oob_res["after_error"])
        self.assertIn("out of bounds", oob_res["after_error"])

    def test_multicore_disjoint_grid_add_with_tail_undef_slicing(self) -> None:
        pkg = load_case(LINALG_ROOT / "cases" / "flagos_flaggems_add")
        assert pkg.after is not None
        args_len6 = [dict(a) for a in pkg.after.arguments]
        args_len6[4]["value"] = 6
        side6 = replace(pkg.after, grid=[2, 1, 1], arguments=args_len6)
        bufs6 = {k: {**v, "storage_elements": 6, "shape": [6]} for k, v in pkg.buffers.items()}
        res = eval_kernel_side(
            side6,
            bufs6,
            {"input0": [1.0, 2.0, 3.0, 4.0, 5.0, 6.0], "input1": [10.0, 20.0, 30.0, 40.0, 50.0, 60.0]},
        )
        self.assertTrue(res.ok, msg=res.error)
        self.assertEqual(res.outputs["output0"], [11.0, 22.0, 33.0, 44.0, 55.0, 66.0])

    def test_multicore_data_race_detected(self) -> None:
        pkg = load_case(LINALG_ROOT / "cases" / "flagos_flaggems_add")
        assert pkg.before is not None
        mlir_text = pkg.before.mlir_path.read_text(encoding="utf-8")
        racy_mlir = mlir_text.replace(
            "%0 = arith.muli %arg9, %c4_i32 : i32",
            "%0 = arith.constant 0 : i32",
        )
        racy_side = replace(pkg.before, kernel=parse_linalg_mlir(racy_mlir), grid=[2, 1, 1])
        res = eval_kernel_side(
            racy_side,
            pkg.buffers,
            {"input0": [1.0, 2.0, 3.0], "input1": [4.0, 5.0, 6.0]},
        )
        self.assertFalse(res.ok)
        self.assertIsNotNone(res.error)
        self.assertIn("data race", res.error)

    def test_uninitialized_undef_escape_detected(self) -> None:
        pkg = load_case(LINALG_ROOT / "cases" / "flagos_flaggems_add")
        assert pkg.before is not None
        mlir_text = pkg.before.mlir_path.read_text(encoding="utf-8")
        leaky_mlir = mlir_text.replace(
            "%extracted_slice = tensor.extract_slice %8[0] [%5] [1]",
            "%extracted_slice = tensor.extract_slice %8[0] [%c4] [1]",
        ).replace(
            "%subview_6 = memref.subview %reinterpret_cast_5[0] [%5] [1]",
            "%subview_6 = memref.subview %reinterpret_cast_5[0] [%c4] [1]",
        )
        leaky_side = replace(pkg.before, kernel=parse_linalg_mlir(leaky_mlir))
        bufs4 = {k: {**v, "storage_elements": 4, "shape": [4]} for k, v in pkg.buffers.items()}
        res = eval_kernel_side(
            leaky_side,
            bufs4,
            {"input0": [1.0, 2.0, 3.0, 4.0], "input1": [5.0, 6.0, 7.0, 8.0]},
        )
        self.assertFalse(res.ok)
        self.assertIsNotNone(res.error)
        self.assertIn("uninitialized", res.error)

    def test_generated_ast_modules_up_to_date(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", str(LINALG_ROOT / "tools" / "gen_ast_modules.py"), "--check"],
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)

    def test_no_sorry_or_axiom_in_lean_semantics(self) -> None:
        pat = re.compile(r"\b(sorry|axiom)\b")
        for path in sorted((LINALG_ROOT / "lean" / "semantics").rglob("*.lean")):
            text = path.read_text(encoding="utf-8")
            self.assertIsNone(pat.search(text), msg=f"Found sorry/axiom in {path}")

    def test_embedded_deep_ast_matches_parsed_mlir(self) -> None:
        checks = [
            ("flagos_flaggems_add", LINALG_ROOT / "lean/semantics/LinalgVerify/Generated/FlagOSAdd.lean"),
            ("flagos_flaggems_clamp", LINALG_ROOT / "lean/semantics/LinalgVerify/Generated/FlagOSClamp.lean"),
            ("flagos_loop_tiled_add", LINALG_ROOT / "lean/semantics/LinalgVerify/Generated/FlagOSLoopAdd.lean"),
            ("flagos_loop_reduce_max", LINALG_ROOT / "lean/semantics/LinalgVerify/Generated/FlagOSLoopReduceMax.lean"),
            ("flagos_multicore_race_bug", LINALG_ROOT / "lean/semantics/LinalgVerify/Generated/FlagOSMulticoreRace.lean"),
        ]
        for cid, gen_path in checks:
            pkg = load_case(LINALG_ROOT / "cases" / cid)
            gen_src = gen_path.read_text(encoding="utf-8")
            for def_name, side in (("beforeKernel", pkg.before), ("afterKernel", pkg.after)):
                assert side is not None
                emitted = emit_kernel_def(def_name, side.kernel, _build_var_map(side.kernel))
                self.assertIn(emitted.strip(), gen_src, msg=f"{def_name} mismatch in {gen_path.name}")


class TestLinalgEndToEndLean(unittest.TestCase):
    def test_verify_demo_all_cases_end_to_end(self) -> None:
        out_dir = RUNS_BASE / "unittest-run"
        rc = verify_demo_main(["--all", "--out", str(out_dir)])
        self.assertEqual(rc, 0)
        summary = json.loads((out_dir / "summary.json").read_text(encoding="utf-8"))
        self.assertTrue(summary["all_passed"])
        self.assertEqual(summary["case_count"], 9)
        for item in summary["results"]:
            self.assertTrue(item["matches_expected"], msg=f"Case failed: {item['case_id']}")
            self.assertTrue(item["lean"]["lean_checked"], msg=f"Lean failed: {item['lean']}")


if __name__ == "__main__":
    unittest.main()
