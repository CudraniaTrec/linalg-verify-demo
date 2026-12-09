# MLIR Linalg + Huawei Ascend Verification Architecture

## Overview

`frameworks/linalg/` is a self-contained verification subproject modeled structurally after `frameworks/ttir/`, adapted from Triton IR (`tt.*`) to post-bufferization / tensor-level MLIR **Linalg** lowered by Huawei Ascend's FlagTree pipeline (`triton-to-linalg-incubated`).

The framework is designed around two goals:

1. **Dual-track IR verification** on lowered MLIR Linalg kernels:
   - **Equivalence track (`mode = "pair"`)**: Compare a `before` kernel against an `after` kernel (e.g., FlagGems original vs Ascend variant), checking MemRef/Tensor bounds safety, finite rational equivalence, IEEE-754 special-value divergence (`NaN`, `±Inf`), and witness capture.
   - **Single-kernel safety & spec track (`mode = "single_spec"`)**: Verify a standalone lowered kernel against strict `MemRefView` bounds and a reference mathematical specification (`diagSpec`), paired with an out-of-bounds regression control (`oob_control`) to prove the verifier detects tail-block slice bugs.
2. **Standalone exportability**: All Lean 4 sources, Python modules, cases, specs, and tests live strictly inside `frameworks/linalg/` with relative imports and `lakefile.toml`, allowing clean subtree extraction to a standalone repository (e.g., under `Catenaris-Labs`).

## Pipeline Flow

```
  Huawei Ascend .linalg.mlir + case.json
                  │
                  ▼
     [ frontend/parser.py & package.py ]
       - Parses standard MLIR Linalg + `scf.if` / `scf.for` (`iter_args`, `scf.yield`)
       - Rejects unknown dialect ops (UnsupportedMLIRError)
       - Extracts Huawei ABI attributes (SyncBlockLockArgIdx, WorkspaceArgIdx,
         mix_mode, parallel_mode, global_kernel)
       - Binds Ascend launch ABI: [Lock, Workspace] + program args + [grid_xyz, pid_xyz]
                  │
        ┌─────────┴───────────────────────┐
        ▼                                 ▼
[ python/evaluator.py ]          [ python/lean_emitter.py & tools/gen_ast_modules.py ]
  Fast probe screener              Generates LinalgVerify/Generated/*.lean & VerifyTask.lean
  - Bounded views & scf.for        - Auto-generated Deep ASTs checked against .linalg.mlir
  - IEEE special probes            - Runs `lake env lean` kernel check
  - Multi-core separated check     - Links concrete checks + parametric inductive proofs
```

## Comparison with `frameworks/ttir/`

| Dimension | `frameworks/ttir/` | `frameworks/linalg/` |
|---|---|---|
| Target IR level | Triton IR (`tt.load`, `tt.store`, `tt.make_range`, block pointers) | MLIR Linalg (`linalg.fill`, `memref.reinterpret_cast`, `memref.subview`, `memref.copy`, `bufferization.*`, `tensor.extract_slice`, `arith.*`, `math.*`, `scf.if`, `scf.for`) |
| Memory model | Pointer-offset loads/stores with masks | Explicit `(bufId, offset, sizes, strides)` `MemRefView` + core-private UB (`memref.alloc`) + shared `gm` + multi-core `separated` / `mergeEffects` |
| Ascend ABI handling | Not Ascend-specific | First-class support for FlagTree Ascend header attributes and `(SyncBlockLock, Workspace, ..., grid_xyz, pid_xyz)` calling convention |
| Proof trust base | Lean 4.23.0 + Python VC/SMT | Pure Lean 4.23.0 kernel (0 `axiom`, 0 `sorry`) + auto-generated `Generated/*.lean` ASTs + Python pre-screener |
| Output location | `.local/runs/<owner>/<run>/` | `.local/runs/linalg/<run>/` |

## Huawei Ascend Dialect Strategy

### Phase 1 (Implemented Now)

Phase 1 targets real `.linalg.mlir` outputs emitted by FlagTree's `--triton-to-linalg-incubated` pass on FlagOS kernels before full Ascend NPU codegen:

- Parses and executes standard MLIR dialects (`func`, `arith`, `math`, `memref`, `tensor`, `bufferization`, `linalg`, `scf`, including `scf.if` and `scf.for` with `iter_args`/`scf.yield`).
- Parses Huawei Ascend function attributes: `SyncBlockLockArgIdx`, `WorkspaceArgIdx`, `mix_mode`, `parallel_mode`, `global_kernel`.
- Recognizes `tt.divisibility` / `tt.tensor_kind` argument metadata and `hivm.unlikely_condition` annotations on `scf.if` tail guards.
- Enforces strict bounds, uninitialized `.undef` checks, and multi-core `separated` write-race checks across `memref.subview` + `memref.copy`, `bufferization.to_tensor`, `linalg.fill`, `tensor.extract_slice`, and `bufferization.materialize_in_destination`.

### Phase 2 (Planned Extension: `hfusion` & `hivm`)

Future increments remain cleanly isolated to extensions of `frontend/parser.py`, `lean/semantics/LinalgVerify/Syntax.lean`, and `lean/semantics/LinalgVerify/Denotational.lean`:

- **`hfusion.*` dialect**: Kernel fusion regions, multi-op generic elementwise/reduction fusion, and layout annotations before buffer scheduling.
- **`hivm.*` dialect**: Explicit Da Vinci memory spaces (`gm`, `ub`, `l1`), DMA copy instructions (`hivm.hir.load` / `hivm.hir.store`), synchronization barriers (`SyncBlockLock`), and vectorized/cube core dispatch (`mix_mode = "aiv"` vs `"aic"`).
- **Automated symbolic lifting / SMT**: Synthesize parametric Deep-to-Shallow bridge theorems and loop invariants directly from `Generated/*.lean` + `DenoteLemmas.lean` across arbitrary shapes without manual per-op tactic scripts.

## Trust Boundary & Limitations

- The Lean semantics adopts **Deep Embedding (`Syntax.lean` AST + single trusted `denoteGrid` / `denoteStmt` evaluator in `Denotational.lean`) paired with auto-generated `LinalgVerify.Generated.*` ASTs and kernel-checked Shallow/inductive projections** in `LinalgVerify.Proofs.*`. `tools/gen_ast_modules.py --check` enforces that every `Generated/*.lean` module matches `parser.py` + `lean_emitter.py` output verbatim; curated proofs prove inside Lean 4 that `denoteGridOutput` matches simplified mathematical Shallow specifications across symbolic values, `scf.for` loops (`runForTrips_rel`), and parametric multi-core grids (`(N, gx)`), alongside universal order-independence (`DenoteLemmas.denoteGrid_merge_order_independent`).
- Source Triton-to-MLIR compiler pass faithfulness, `±0` sign bits on floats, and physical Ascend NPU runtime behavior (rounding modes, hardware scheduling beyond separated footprints) are outside the current checked IR model boundary.
