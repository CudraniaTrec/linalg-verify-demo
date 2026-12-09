<p align="left">
  <a href="https://catenaris.ai/">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="assets/catenaris-full-white.svg" />
      <source media="(prefers-color-scheme: light)" srcset="assets/catenaris-full-ink.svg" />
      <img src="assets/catenaris-full-ink.svg" alt="Catenaris" width="168" />
    </picture>
  </a>
</p>

# Linalg + Huawei Ascend Formal Verification Workbench

**Live Interactive Demo (Personal Preview):** https://cudraniatrec.github.io/linalg-verify-demo/ · **Catenaris Homepage:** https://catenaris.ai/

Machine-checked formal verification workbench for **MLIR Linalg** kernels lowered through Huawei Ascend's FlagTree (`--triton-to-linalg-incubated`) compiler pipeline on **FlagOS / FlagGems** operators. Powered by a unified **concurrency-aware denotational semantics in pure Lean 4.23.0** (`denoteGrid` / `denoteGridOutput`, `0 sorry`, `0 custom axioms`, zero Mathlib dependencies), auto-generated Deep AST modules (`Generated/*.lean`), and a zero-dependency Python web workbench and bounded evaluator.

- Jump directly to cases in the browser:
  [FlagGems Clamp (`NaN` bug caught)](https://cudraniatrec.github.io/linalg-verify-demo/?case=flagos_flaggems_clamp) ·
  [Ascend Diag (`%c128` OOB caught)](https://cudraniatrec.github.io/linalg-verify-demo/?case=flagos_ascend_diag_oob_bug) ·
  [Ascend Diag (dead-fill proved)](https://cudraniatrec.github.io/linalg-verify-demo/?case=flagos_ascend_diag) ·
  [Tiled Loop Add (`∀ N, gx` `scf.for`)](https://cudraniatrec.github.io/linalg-verify-demo/?case=flagos_loop_tiled_add) ·
  [Loop Reduce Max (`iter_args` NaN vs `4·k`)](https://cudraniatrec.github.io/linalg-verify-demo/?case=flagos_loop_reduce_max) ·
  [Multi-Core Race (`%pid * 2` collision)](https://cudraniatrec.github.io/linalg-verify-demo/?case=flagos_multicore_race_bug)

---

## Architecture Highlights

- **Frontend + Auto-Generated Deep AST (`tools/gen_ast_modules.py`)**: Strictly parses MLIR Linalg (`func`, `arith`, `math`, `memref`, `tensor`, `bufferization`, `linalg`, `scf.if`, and counted `scf.for` with `iter_args`/`scf.yield`) + Ascend ABI metadata, emitting `lean/semantics/LinalgVerify/Generated/*.lean` directly from `.linalg.mlir` (`--check` verified).
- **Unified Concurrent Denotational Semantics (`Denotational.lean`, `Memory.lean`)**: Separates shared Global Memory (`gm`) from core-private UB (`memref.alloc` initialized to `.undef`), enforces `separated` read/write footprints across multi-core grids, proves merge order-independence (`denoteGrid_merge_order_independent`), and executes `scf.for` deterministically via `runForTrips`.
- **Parametric Lean 4 Proofs (`Proofs/*.lean`)**: Projects Deep AST `denoteGridOutput` evaluations to clean mathematical specs across arbitrary symbolic lengths `N` and grid dimensions `gx > 0`.

---

## Workbench Preview

### 1. Real Compiler Bug Caught on `FlagGems Clamp` (`NaN` vs Finite Inputs)

![FlagGems Clamp NaN divergence and MLIR diff](assets/workbench-clamp.png)

*Ascend `arith.maxnumf`/`arith.minnumf` lowering replaces `NaN` with `-0.5`, whereas the original `cmpf une` + `select` preserves `NaN`; at the same time, Lean 4 proves both kernels identical across every finite `QVal` input on arbitrary `(N, gx)`.*

### 2. Parametric Bounds Proof & `%c128` OOB Detection on `Ascend 2D Diagonal`

![Ascend 2D Diagonal strided memory bounds](assets/workbench-diag.png)

*Interactive `6 × 10` strided memory layout showing tail guards keeping all diagonal reads within capacity (`max addr 55 < 60`) while catching the unguarded `%c128` control kernel reading address `66` out of bounds.*

---

## Verification Suite (9 Program Pairs: 5 Proved, 4 Falsified)

Every case in the suite compares a **before** vs **after** MLIR Linalg program pair (`mode = "pair"`). Cases 1–5 use real FlagTree `--triton-to-linalg-incubated` captures from FlagOS / FlagGems (plus dead-fill optimization & unguarded `%c128` OOB pair on `diag`). Cases 6–9 exercise `scf.for` loop induction, `iter_args` accumulation, and 2-core data-race detection:

| Case | Outcome | Provenance | Verdict | Verified Property | Lean Proof Module |
| --- | --- | --- | --- | --- | --- |
| `flagos_flaggems_clamp` | Falsified | Real FlagTree capture | `COUNTEREXAMPLE_OUTPUT_DIFF` | `NaN` drops to `-0.5` on Ascend; finite `QVal` equivalent (`∀ N, gx`) | `LinalgVerify.Proofs.FlagOSClamp` |
| `flagos_ascend_diag_oob_bug` | Falsified | Real FlagTree capture (OOB pair) | `BOUNDS_VIOLATION` | Guarded `%16` safe vs unguarded `%c128` addr `66` OOB on `6 × 10` | `LinalgVerify.Proofs.FlagOSDiagOobBug` |
| `flagos_loop_reduce_max` | Falsified | Loop extension | `COUNTEREXAMPLE_OUTPUT_DIFF` | `scf.for iter_args` `NaN` divergence (`1.5` vs `NaN`) + finite `4·k` equivalence | `LinalgVerify.Proofs.FlagOSLoopReduceMax` |
| `flagos_multicore_race_bug` | Falsified | Concurrency extension | `DATA_RACE` | Before stride-4 `separated = true` vs after stride-2 write race on `output0[2..3]` | `LinalgVerify.Proofs.FlagOSMulticoreRace` |
| `flagos_flaggems_add` | Proved | Real FlagTree capture | `SAFE_AND_EQUIVALENT` | `x + y = x + y * sitofp(1)` across `FVal` (`∀ N, gx`), 2-core & negative controls | `LinalgVerify.Proofs.FlagOSAdd` |
| `flagos_flaggems_abs` | Proved | Real FlagTree capture | `SAFE_AND_EQUIVALENT` | Structural `math.absf` equivalence & tail bounds (`∀ N, gx`) | `LinalgVerify.Proofs.FlagOSAbs` |
| `flagos_flaggems_sub` | Proved | Real FlagTree capture | `SAFE_AND_EQUIVALENT` | `x - y = x - y * sitofp(1)` across `FVal` & `MemRef` bounds (`∀ N, gx`) | `LinalgVerify.Proofs.FlagOSSub` |
| `flagos_ascend_diag` | Proved | Real FlagTree capture | `SAFE_AND_EQUIVALENT` | Guarded `before` vs dead-fill-eliminated `after` equal `diagSpec`; parametric `6 × 10` bounds | `LinalgVerify.Proofs.FlagOSDiagAscend` |
| `flagos_loop_tiled_add` | Proved | Loop extension | `SAFE_AND_EQUIVALENT` | Grid-strided `scf.for` loop equivalence (`∀ N, gx > 0`) + mod-partitioned cores | `LinalgVerify.Proofs.FlagOSLoopAdd` |

---

## How Verification Works

1. **`Lean Check` (`VerifyTask.lean`)**: Automatically lowers the parsed MLIR Linalg kernels into Lean 4 and runs concrete probe stores, `separated` race checks, `.undef` checks, and MemRef bounds checks via `by decide` (also runs live on edits in the Sandbox).
2. **`Theorem` (`lean/semantics/LinalgVerify/Proofs/*.lean`)**: Machine-checked universal and inductive proofs over auto-generated Deep ASTs (`Generated/*.lean`) and `denoteGridOutput` with `0 sorry` and `0` custom axioms.

---

## Quickstart (Local Live Lean 4)

Requires **Lean 4.23.0** (`lake`) and **Python 3.10+** (standard library only):

```bash
# 1. Verify auto-generated Deep AST modules match .linalg.mlir sources
python3 -B tools/gen_ast_modules.py --check

# 2. Build the pure Lean 4.23.0 semantics, generated ASTs, and proofs library
lake build

# 3. Verify all 9 FlagOS Ascend cases end-to-end
python3 -B tools/verify_demo.py --all

# 4. Launch the interactive local workbench (live Lean 4 + Sandbox)
python3 -B tools/workbench.py --port 8765
# Open http://127.0.0.1:8765

# 5. Run unit, API, and static export tests
python3 -B -m unittest discover -s tests -v

# 6. Re-export static GitHub Pages bundle from tools/ui/ into docs/
python3 -B tools/export_static_demo.py --out docs
```

---

## Repository Structure

```text
.
├── assets/          # Catenaris brand marks (light/dark SVG) & README screenshots
├── cases/           # 9 FlagOS Huawei Ascend before/after .linalg.mlir pairs & SHA-256 manifests
├── frontend/        # Strict MLIR Linalg + scf.for parser & Ascend launch ABI binder
├── lean/            # Pure Lean 4.23.0 semantics (Values, Memory, Syntax, Denotational, DenoteLemmas), Generated/, Proofs/
├── python/          # Bounded MemRef/Tensor evaluator & standalone VerifyTask.lean emitter
├── specs/           # Architecture and formal semantics documentation
├── tests/           # End-to-end Lean, HTTP workbench, and static export tests
├── tools/           # AST module generator (gen_ast_modules.py), CLI runner, workbench server, exporter, and UI (tools/ui/)
└── docs/            # GitHub Pages static bundle generated from tools/ui/ + snapshot.json
```
