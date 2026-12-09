"""Reference MLIR Linalg evaluator with strict MemRef bounds checking & IEEE-754 probes."""
from __future__ import annotations

from dataclasses import dataclass, field
import math
from typing import Any, Dict, List, Optional, Tuple

from frontend.package import CasePackage, KernelSide, bind_ascend_launch_args
from frontend.parser import KernelFunc, Stmt


_UNDEF = object()


class LinalgBoundsError(RuntimeError):
    """Raised when a MemRef or Tensor view access goes out of bounds."""

    def __init__(self, op: str, buf_id: str, addr: int, capacity: int) -> None:
        super().__init__(f"{op}: buffer '{buf_id}' address {addr} out of bounds [0, {capacity})")
        self.op = op
        self.buf_id = buf_id
        self.addr = addr
        self.capacity = capacity


class LinalgUndefError(RuntimeError):
    """Raised when uninitialized (`.undef`) lanes escape to GM, memref.copy, or scalar control."""

    def __init__(self, op: str, buf_id: str, addr: int) -> None:
        super().__init__(f"{op}: uninitialized (.undef) access on '{buf_id}' at index {addr}")
        self.op = op
        self.buf_id = buf_id
        self.addr = addr


class LinalgDataRaceError(RuntimeError):
    """Raised when distinct concurrent cores exhibit W-W, R-W, or W-R conflicts on GM."""

    def __init__(self, pid1: int, pid2: int, buf_id: str, addr: int) -> None:
        super().__init__(f"data race between cores {pid1} and {pid2} on '{buf_id}' at index {addr}")
        self.pid1 = pid1
        self.pid2 = pid2
        self.buf_id = buf_id
        self.addr = addr


def _is_undef(v: Any) -> bool:
    return v is _UNDEF


def _format_elem(v: Any) -> str:
    return "undef" if _is_undef(v) else str(v)


@dataclass
class MemRefView:
    buf_id: str
    offset: int
    sizes: List[int]
    strides: List[int]

    def addr_at(self, k: int) -> int:
        return self.offset + k * self.strides[0]


@dataclass
class EvalResult:
    ok: bool
    outputs: Dict[str, List[Any]] = field(default_factory=dict)
    error: Optional[str] = None
    accesses: List[Tuple[str, str, int, int]] = field(default_factory=list)


def _isnan(v: Any) -> bool:
    return isinstance(v, float) and math.isnan(v)


def _f_maxnum(a: float, b: float) -> float:
    if math.isnan(a):
        return b
    if math.isnan(b):
        return a
    return max(a, b)


def _f_minnum(a: float, b: float) -> float:
    if math.isnan(a):
        return b
    if math.isnan(b):
        return a
    return min(a, b)


def _f_cmp(pred: str, a: float, b: float) -> bool:
    if pred == "ogt":
        return (not math.isnan(a)) and (not math.isnan(b)) and a > b
    if pred == "olt":
        return (not math.isnan(a)) and (not math.isnan(b)) and a < b
    if pred == "une":
        return math.isnan(a) or math.isnan(b) or (a != b)
    raise ValueError(f"Unsupported cmpf predicate: {pred}")


def _elem_equiv(a: Any, b: Any) -> bool:
    if _is_undef(a) or _is_undef(b):
        return _is_undef(a) and _is_undef(b)
    if isinstance(a, float) or isinstance(b, float):
        fa, fb = float(a), float(b)
        if math.isnan(fa) and math.isnan(fb):
            return True
        if math.isnan(fa) or math.isnan(fb):
            return False
        return fa == fb
    return a == b


def _check_view_bounds(
    op: str,
    view: MemRefView,
    target_store: Dict[str, List[Any]],
    accesses: List[Tuple[str, str, int, int]],
    record_access: bool = True,
) -> List[Any]:
    buf = target_store[view.buf_id]
    cap = len(buf)
    size = view.sizes[0]
    for k in range(size):
        addr = view.addr_at(k)
        if addr < 0 or addr >= cap:
            raise LinalgBoundsError(op, view.buf_id, addr, cap)
        if record_access:
            accesses.append((op, view.buf_id, addr, cap))
    return buf


def _read_view(
    op: str,
    view: MemRefView,
    gm: Dict[str, List[Any]],
    ub: Dict[str, List[Any]],
    reads: List[Tuple[str, int]],
    accesses: List[Tuple[str, str, int, int]],
    reject_undef: bool,
) -> List[Any]:
    is_ub = view.buf_id in ub
    target = ub if is_ub else gm
    buf = _check_view_bounds(op, view, target, accesses, record_access=not is_ub)
    vals: List[Any] = []
    for k in range(view.sizes[0]):
        addr = view.addr_at(k)
        val = buf[addr]
        if reject_undef and _is_undef(val):
            raise LinalgUndefError(op, view.buf_id, addr)
        if not is_ub:
            reads.append((view.buf_id, addr))
        vals.append(val)
    return vals


def _write_view(
    op: str,
    view: MemRefView,
    vals: List[Any],
    gm: Dict[str, List[Any]],
    ub: Dict[str, List[Any]],
    writes: Dict[Tuple[str, int], Any],
    accesses: List[Tuple[str, str, int, int]],
    reject_undef_on_global: bool,
) -> None:
    if len(vals) != view.sizes[0]:
        raise ValueError(f"{op} size mismatch: {len(vals)} != {view.sizes[0]}")
    is_ub = view.buf_id in ub
    target = ub if is_ub else gm
    buf = _check_view_bounds(op, view, target, accesses, record_access=not is_ub)
    for k, val in enumerate(vals):
        addr = view.addr_at(k)
        if (not is_ub) and reject_undef_on_global and _is_undef(val):
            raise LinalgUndefError(op, view.buf_id, addr)
        buf[addr] = val
        if not is_ub:
            writes[(view.buf_id, addr)] = val


def _require_defined_scalar(op: str, v: Any) -> Any:
    if _is_undef(v):
        raise LinalgUndefError(op, "<scalar>", 0)
    return v


def _exec_stmts(
    stmts: List[Stmt],
    env: Dict[str, Any],
    gm: Dict[str, List[Any]],
    ub: Dict[str, List[Any]],
    alloc_counter: List[int],
    reads: List[Tuple[str, int]],
    writes: Dict[Tuple[str, int], Any],
    accesses: List[Tuple[str, str, int, int]],
) -> bool:
    for s in stmts:
        op = s.op
        a = s.args
        if op == "return":
            return True
        if op == "arith.constant":
            env[s.dst] = a["value"]
        elif op in {"arith.addi", "arith.subi", "arith.muli", "arith.minsi", "arith.maxsi"}:
            x = int(_require_defined_scalar(op, env[a["lhs"]]))
            y = int(_require_defined_scalar(op, env[a["rhs"]]))
            if op == "arith.addi":
                env[s.dst] = x + y
            elif op == "arith.subi":
                env[s.dst] = x - y
            elif op == "arith.muli":
                env[s.dst] = x * y
            elif op == "arith.minsi":
                env[s.dst] = min(x, y)
            else:
                env[s.dst] = max(x, y)
        elif op == "arith.cmpi":
            x = int(_require_defined_scalar(op, env[a["lhs"]]))
            y = int(_require_defined_scalar(op, env[a["rhs"]]))
            if a["pred"] != "slt":
                raise ValueError(f"Unsupported cmpi predicate: {a['pred']}")
            env[s.dst] = x < y
        elif op in {"arith.extsi", "arith.trunci", "arith.index_cast"}:
            env[s.dst] = int(_require_defined_scalar(op, env[a["src"]]))
        elif op == "arith.sitofp":
            env[s.dst] = float(int(_require_defined_scalar(op, env[a["src"]])))
        elif op == "memref.reinterpret_cast":
            base_v: MemRefView = env[a["src"]]
            off_expr = str(a["offset"])
            stride_expr = str(a["stride"])
            off = int(_require_defined_scalar(op, env[off_expr])) if off_expr.startswith("%") else int(off_expr)
            stride = int(_require_defined_scalar(op, env[stride_expr])) if stride_expr.startswith("%") else int(stride_expr)
            env[s.dst] = MemRefView(base_v.buf_id, off, [int(a["size"])], [stride])
        elif op == "memref.alloc":
            idx = alloc_counter[0]
            alloc_counter[0] += 1
            buf_id = f"__alloc_{idx}"
            size = int(a["size"])
            ub[buf_id] = [_UNDEF] * size
            env[s.dst] = MemRefView(buf_id, 0, [size], [1])
        elif op == "memref.subview":
            src_v: MemRefView = env[a["src"]]
            off_expr = str(a["offset"])
            sz_expr = str(a["size"])
            off = int(_require_defined_scalar(op, env[off_expr])) if off_expr.startswith("%") else int(off_expr)
            sz = int(_require_defined_scalar(op, env[sz_expr])) if sz_expr.startswith("%") else int(sz_expr)
            if sz < 0:
                target = ub if src_v.buf_id in ub else gm
                raise LinalgBoundsError("memref.subview", src_v.buf_id, sz, len(target[src_v.buf_id]))
            stride = int(a["stride"])
            env[s.dst] = MemRefView(
                src_v.buf_id,
                src_v.offset + off * src_v.strides[0],
                [sz],
                [stride * src_v.strides[0]],
            )
        elif op == "memref.copy":
            sv: MemRefView = env[a["src"]]
            dv: MemRefView = env[a["dst"]]
            vals = _read_view("memref.copy(src)", sv, gm, ub, reads, accesses, reject_undef=True)
            _write_view("memref.copy(dst)", dv, vals, gm, ub, writes, accesses, reject_undef_on_global=True)
        elif op == "bufferization.to_tensor":
            sv: MemRefView = env[a["src"]]
            env[s.dst] = _read_view("bufferization.to_tensor", sv, gm, ub, reads, accesses, reject_undef=False)
        elif op == "tensor.empty":
            size = int(a["size"])
            env[s.dst] = [_UNDEF] * size
        elif op == "linalg.fill_memref":
            dv: MemRefView = env[a["out"]]
            val = _require_defined_scalar("linalg.fill(memref)", env[a["val"]])
            _write_view("linalg.fill(memref)", dv, [val] * dv.sizes[0], gm, ub, writes, accesses, reject_undef_on_global=True)
        elif op == "linalg.fill_tensor":
            val = _require_defined_scalar("linalg.fill(tensor)", env[a["val"]])
            env[s.dst] = [val] * int(a["size"])
        elif op in {"arith.addf", "arith.subf", "arith.mulf", "arith.maxnumf", "arith.minnumf"}:
            lhs, rhs = env[a["lhs"]], env[a["rhs"]]
            if op == "arith.addf":
                env[s.dst] = [_UNDEF if (_is_undef(x) or _is_undef(y)) else float(x) + float(y) for x, y in zip(lhs, rhs)]
            elif op == "arith.subf":
                env[s.dst] = [_UNDEF if (_is_undef(x) or _is_undef(y)) else float(x) - float(y) for x, y in zip(lhs, rhs)]
            elif op == "arith.mulf":
                env[s.dst] = [_UNDEF if (_is_undef(x) or _is_undef(y)) else float(x) * float(y) for x, y in zip(lhs, rhs)]
            elif op == "arith.maxnumf":
                env[s.dst] = [_UNDEF if (_is_undef(x) or _is_undef(y)) else _f_maxnum(float(x), float(y)) for x, y in zip(lhs, rhs)]
            else:
                env[s.dst] = [_UNDEF if (_is_undef(x) or _is_undef(y)) else _f_minnum(float(x), float(y)) for x, y in zip(lhs, rhs)]
        elif op == "math.absf":
            env[s.dst] = [_UNDEF if _is_undef(x) else abs(float(x)) for x in env[a["src"]]]
        elif op == "arith.cmpf":
            lhs, rhs = env[a["lhs"]], env[a["rhs"]]
            pred = str(a["pred"])
            env[s.dst] = [None if (_is_undef(x) or _is_undef(y)) else _f_cmp(pred, float(x), float(y)) for x, y in zip(lhs, rhs)]
        elif op == "arith.ori":
            lhs, rhs = env[a["lhs"]], env[a["rhs"]]
            env[s.dst] = [None if (x is None or y is None) else (bool(x) or bool(y)) for x, y in zip(lhs, rhs)]
        elif op == "arith.select":
            cs, ts, fs = env[a["cond"]], env[a["t"]], env[a["f"]]
            env[s.dst] = [_UNDEF if c is None else (tv if c else fv) for c, tv, fv in zip(cs, ts, fs)]
        elif op == "scf.if":
            if bool(_require_defined_scalar(op, env[a["cond"]])):
                halted = _exec_stmts(a["then"], env, gm, ub, alloc_counter, reads, writes, accesses)
                if halted:
                    return True
        elif op == "scf.for":
            lb_expr, ub_expr, step_expr = str(a["lb"]), str(a["ub"]), str(a["step"])
            lb = int(_require_defined_scalar(op, env[lb_expr])) if lb_expr.startswith("%") else int(lb_expr)
            ub_val = int(_require_defined_scalar(op, env[ub_expr])) if ub_expr.startswith("%") else int(ub_expr)
            step = int(_require_defined_scalar(op, env[step_expr])) if step_expr.startswith("%") else int(step_expr)
            if step <= 0:
                raise ValueError(f"scf.for step must be positive, got {step}")
            trips = ((ub_val - lb - 1) // step + 1) if lb < ub_val else 0
            acc_var = a.get("acc")
            init_var = a.get("init")
            yield_var = a.get("yield")
            if acc_var:
                env[acc_var] = env[init_var]
            cur_iv = lb
            for _ in range(trips):
                env[a["iv"]] = cur_iv
                halted = _exec_stmts(a["body"], env, gm, ub, alloc_counter, reads, writes, accesses)
                if halted:
                    return True
                if acc_var and yield_var:
                    env[acc_var] = env[yield_var]
                cur_iv += step
            if s.dst is not None and acc_var:
                env[s.dst] = env[acc_var]
        elif op == "tensor.extract_slice":
            src_t: List[Any] = env[a["src"]]
            off_expr = str(a["offset"])
            sz_expr = str(a["size"])
            off = int(_require_defined_scalar(op, env[off_expr])) if off_expr.startswith("%") else int(off_expr)
            sz = int(_require_defined_scalar(op, env[sz_expr])) if sz_expr.startswith("%") else int(sz_expr)
            if off < 0 or off + sz > len(src_t):
                raise LinalgBoundsError("tensor.extract_slice", "<tensor>", off + sz, len(src_t))
            env[s.dst] = list(src_t[off : off + sz])
        elif op == "bufferization.materialize_in_destination":
            src_t: List[Any] = env[a["src"]]
            dv: MemRefView = env[a["dst"]]
            _write_view("bufferization.materialize_in_destination", dv, src_t, gm, ub, writes, accesses, reject_undef_on_global=True)
        else:
            raise ValueError(f"Unhandled MLIR op in evaluator: {op}")
    return False


def eval_kernel_side(
    side: KernelSide, buffers_spec: Dict[str, Dict[str, Any]], input_overrides: Dict[str, List[Any]]
) -> EvalResult:
    """Execute one side across its launch grid concurrently with `.undef` & data-race checks."""
    gm0: Dict[str, List[Any]] = {
        "__sync_block_lock": [0] * 64,
        "__workspace": [0] * 64,
    }
    for bname, binfo in buffers_spec.items():
        cap = int(binfo["storage_elements"])
        if bname in input_overrides:
            vals = list(input_overrides[bname])
            if len(vals) != cap:
                raise ValueError(f"Override length {len(vals)} != buffer '{bname}' capacity {cap}")
            gm0[bname] = vals
        else:
            init = 0.0 if "float" in binfo["dtype"] else 0
            gm0[bname] = [init] * cap

    accesses: List[Tuple[str, str, int, int]] = []
    core_effects: List[Tuple[int, set[Tuple[str, int]], Dict[Tuple[str, int], Any]]] = []
    gx, gy, gz = side.grid
    try:
        for px in range(gx):
            for py in range(gy):
                for pz in range(gz):
                    core_idx = (px * gy + py) * gz + pz
                    gm_core = {k: list(v) for k, v in gm0.items()}
                    ub_core: Dict[str, List[Any]] = {}
                    reads_core: List[Tuple[str, int]] = []
                    writes_core: Dict[Tuple[str, int], Any] = {}
                    alloc_counter = [0]
                    bound = bind_ascend_launch_args(side, side.grid, [px, py, pz])
                    env: Dict[str, Any] = {}
                    for k, desc in bound.items():
                        if desc[0] == "memref":
                            buf_id = desc[1]
                            cap = len(gm_core[buf_id])
                            env[k] = MemRefView(buf_id, 0, [cap], [1])
                        else:
                            env[k] = desc[2]
                    _exec_stmts(side.kernel.body, env, gm_core, ub_core, alloc_counter, reads_core, writes_core, accesses)
                    core_effects.append((core_idx, set(reads_core), writes_core))

        for i in range(len(core_effects)):
            p1, r1, w1 = core_effects[i]
            w1_keys = set(w1.keys())
            for j in range(i + 1, len(core_effects)):
                p2, r2, w2 = core_effects[j]
                w2_keys = set(w2.keys())
                overlap = (w1_keys & w2_keys) or (r1 & w2_keys) or (w1_keys & r2)
                if overlap:
                    buf_id, addr = sorted(overlap)[0]
                    raise LinalgDataRaceError(p1, p2, buf_id, addr)

        for _, _, w_map in core_effects:
            for (buf_id, addr), val in w_map.items():
                gm0[buf_id][addr] = val
    except (LinalgBoundsError, LinalgUndefError, LinalgDataRaceError) as exc:
        return EvalResult(ok=False, error=str(exc), accesses=accesses)

    outputs = {name: list(gm0[name]) for name in buffers_spec}
    return EvalResult(ok=True, outputs=outputs, accesses=accesses)


def _tile_vals(pattern: List[float], cap: int) -> List[float]:
    return [pattern[i % len(pattern)] for i in range(cap)]


def _pair_probes(pkg: CasePackage) -> List[Tuple[str, Dict[str, List[Any]]]]:
    if set(pkg.inputs) == {"input0", "input1"}:
        cap0 = int(pkg.buffers["input0"]["storage_elements"])
        cap1 = int(pkg.buffers["input1"]["storage_elements"])
        if cap0 == 3 and cap1 == 3:
            return [
                ("finite_mixed", {"input0": [-2.5, 0.0, 3.25], "input1": [1.5, -4.0, 2.0]}),
                ("special_ieee", {"input0": [float("nan"), float("inf"), -0.0], "input1": [1.0, 0.0, 1.0]}),
            ]
        nan0 = [float("nan"), float("inf"), -0.0] + [1.25] * max(0, cap0 - 3)
        ones1 = [1.0, 0.0, 1.0] + [2.0] * max(0, cap1 - 3)
        return [
            (
                "finite_mixed",
                {
                    "input0": _tile_vals([-2.5, 0.0, 3.25, 1.5, -1.0, 2.25], cap0),
                    "input1": _tile_vals([1.5, -4.0, 2.0, -0.5, 3.0, 0.5], cap1),
                },
            ),
            ("special_ieee", {"input0": nan0[:cap0], "input1": ones1[:cap1]}),
        ]
    cap0 = int(pkg.buffers["input0"]["storage_elements"])
    if "int" in str(pkg.buffers["input0"]["dtype"]):
        return [("int_matrix", {"input0": [100 + i for i in range(cap0)]})]
    if cap0 == 3:
        return [
            ("finite_mixed", {"input0": [-1.25, 0.25, 2.0]}),
            ("boundary_vals", {"input0": [-0.5, 0.0, 0.5]}),
            ("special_nan", {"input0": [float("nan"), 0.0, 0.0]}),
        ]
    nan_vec = [0.0] * cap0
    nan_vec[0] = float("nan")
    if cap0 >= 5:
        nan_vec[4] = 1.5
    return [
        ("finite_mixed", {"input0": _tile_vals([-1.25, 0.25, 2.0, -0.5, 1.5, -2.0, 0.75, 3.0], cap0)}),
        ("boundary_vals", {"input0": _tile_vals([-0.5, 0.0, 0.5, -1.0], cap0)}),
        ("special_nan", {"input0": nan_vec}),
    ]


def _classify_error_verdict(err_b: Optional[str], err_a: Optional[str]) -> str:
    combined = f"{err_b or ''} {err_a or ''}".lower()
    if "data race" in combined:
        return "DATA_RACE"
    if "uninitialized" in combined:
        return "UNINITIALIZED_ACCESS"
    return "BOUNDS_VIOLATION"


def screen_case(pkg: CasePackage) -> Dict[str, Any]:
    """Run fast Python screening across finite, boundary, and IEEE-754 special probes."""
    if pkg.mode == "pair":
        assert pkg.before is not None and pkg.after is not None
        probes_summary: List[Dict[str, Any]] = []
        counterexample: Optional[Dict[str, Any]] = None
        for pname, ov in _pair_probes(pkg):
            rb = eval_kernel_side(pkg.before, pkg.buffers, ov)
            ra = eval_kernel_side(pkg.after, pkg.buffers, ov)
            if not rb.ok or not ra.ok:
                return {
                    "verdict": _classify_error_verdict(rb.error, ra.error),
                    "probe": pname,
                    "before_error": rb.error,
                    "after_error": ra.error,
                    "probes": probes_summary,
                }
            out_b = rb.outputs["output0"]
            out_a = ra.outputs["output0"]
            eq = len(out_b) == len(out_a) and all(_elem_equiv(x, y) for x, y in zip(out_b, out_a))
            probes_summary.append(
                {
                    "probe": pname,
                    "equal": eq,
                    "before_out": [_format_elem(x) for x in out_b],
                    "after_out": [_format_elem(x) for x in out_a],
                    "checked_accesses": len(rb.accesses) + len(ra.accesses),
                }
            )
            if not eq and counterexample is None:
                counterexample = {
                    "probe": pname,
                    "inputs": {k: [_format_elem(v) for v in vs] for k, vs in ov.items()},
                    "before_out": [_format_elem(x) for x in out_b],
                    "after_out": [_format_elem(x) for x in out_a],
                }
        verdict = "COUNTEREXAMPLE_OUTPUT_DIFF" if counterexample else "SAFE_AND_EQUIVALENT"
        return {"verdict": verdict, "counterexample": counterexample, "probes": probes_summary}

    assert pkg.kernel is not None
    mat = [100 + i for i in range(60)]
    rk = eval_kernel_side(pkg.kernel, pkg.buffers, {"input0": mat})
    expected = [mat[i * 11] for i in range(6)]
    matches_spec = rk.ok and rk.outputs["output0"] == expected
    oob_res = None
    if pkg.oob_control is not None:
        ro = eval_kernel_side(pkg.oob_control, pkg.buffers, {"input0": mat})
        oob_res = {"ok": ro.ok, "error": ro.error}
    verdict = "SAFE_AND_SPEC_EQUIVALENT" if matches_spec else _classify_error_verdict(rk.error, None)
    return {
        "verdict": verdict,
        "error": rk.error,
        "output0": rk.outputs.get("output0") if rk.ok else None,
        "spec_expected": expected,
        "checked_accesses": len(rk.accesses),
        "oob_control": oob_res,
    }
