# Semantics and Proof Ledger

## Value Domain (`LinalgVerify.Values`)

Scalars and tensor elements avoid floating-point axioms by modeling numbers constructively inside Lean 4.23.0:

- `QVal`: Exact rationals `(num : Int, den : Nat)` with `0 < den`, equivalence defined cross-multiplicatively ($a.\text{num} \cdot b.\text{den} = b.\text{num} \cdot a.\text{den}$).
- `FVal`: Extended floating domain `.finite (q : QVal) | .posInf | .negInf | .nan`.
- `ElemVal`: Element sum type `.f32 FVal | .i32 Int | .i64 Int | .idx Int | .bool Bool | .undef`. Uninitialized buffers (`memref.alloc`, `tensor.empty`) initialize every lane to `.undef`, which propagates elementwise through vector tensor ops and raises `.uninitializedAccess` if copied via `memref.copy`, consumed as a scalar, or materialized back to global memory (`bufferization.materialize_in_destination`).

IEEE-754 operations distinguish exact propagation semantics from num-preferring operations:

- `FVal.cmpOgt`, `FVal.cmpOlt`, `FVal.cmpUne`: Strictly follow ordered/unordered comparison rules so `.cmpUne x x = true` iff `x = .nan`.
- `FVal.clampSelect lo hi x`: Models `arith.cmpf ogt/olt/une` + `arith.ori` + `arith.select`, preserving `.nan`.
- `FVal.clampMaxMinNum lo hi x`: Models `arith.maxnumf` followed by `arith.minnumf`, returning `lo` (e.g., `-0.5`) when `x = .nan` while agreeing with `clampSelect` on every finite rational (`FVal.clamp_finite_equiv`).

## Concurrent Denotational Semantics & Footprints (`LinalgVerify.Memory`, `LinalgVerify.Denotational`, `LinalgVerify.DenoteLemmas`)

`frameworks/linalg/` consolidates execution and denotation into a single Deep-Embedded concurrent denotational semantics (`denoteGrid`, aliased as `denote`) modeled after `frameworks/ttir/denotational/`:

`MemRefView` represents strided views explicitly as `(bufId, offset, sizes, strides)`, rather than flat raw pointers. For 1D access index $k \in [0, \text{size1D}(v))$:

$$
\text{addrAt1D}(v, k) = v.\text{offset} + k \cdot v.\text{stride1D}
$$

- **Two-tier GM vs UB separation (`CoreState`)**: Buffers allocated inside a kernel (`memref.alloc`) reside in core-private UB (`CoreState.ub`) initialized to `.undef`. Global buffers live in shared `gm`, and every access validates bounds (`MemRefView.checkIndicesBounds`) while accumulating `CoreEffect` read/write footprints (`reads : List Addr`, `writes : List (Addr × ElemVal)`).
- **Multi-core `separated` & `mergeEffects`**: `denoteGrid k grid mkEnv gm0` evaluates every AI Core coordinate in `grid.allCores` independently from initial `gm0`, rejects any pair with $W_1 \cap W_2$, $R_1 \cap W_2$, or $W_1 \cap R_2$ overlap via `.dataRace`, and merges disjoint writes (`mergeEffects gm0 effects`).
- **Universal order-independence meta-theorem (`DenoteLemmas.denoteGrid_merge_order_independent`)**: Constructively proved in pure Lean 4 for *any* `separated` per-core effects: permuting core execution/merge order (`List.Perm`) leaves the resulting `BufferStore` identical.
- **Auto-generated Deep ASTs & Deep-to-Shallow projections (`LinalgVerify.Generated.*`, `LinalgVerify.Proofs.*`)**: All 9 `pair` cases store their parsed `KernelFunc` ASTs in `LinalgVerify/Generated/*.lean` (verified up to date by `tools/gen_ast_modules.py --check`). Curated proofs import these generated ASTs directly, discharge `denoteGridOutput` via symbolic/inductive reduction, and prove equivalence across finite/arbitrary symbolic `FVal`/`QVal` inputs, `scf.for` trip counts (`runForTrips_rel`), and parametric grids (`separated_1d_of_key_partition`, `separated_1d_of_mod_partition`), plus machine-checked falsification modules (`FlagOSDiagOobBug`, `FlagOSMulticoreRace`, `FlagOSAdd.undef_escape_caught`, `FlagOSClamp.denote_nan_counterexample`, `FlagOSLoopReduceMax.denote_nan_counterexample`).
- **Counted `scf.for` loops (`runForTrips`, `scfForTrips`)**: For positive constant/dynamic step `0 < step`, `scf.for` computes deterministic trip count $\lceil \max(0, \text{ub} - \text{lb}) / \text{step} \rceil$ (`scfForTrips`) and executes `runForTrips` carrying optional `(iterVar, initVar)` tensor/scalar state and `scf.yield` bindings, supporting both lockstep simulation (`runForTrips_rel`) and inductive state invariants (`runForTrips_invariant`).
- `denoteGridOutput` / `denoteOutput`, `PairEquivAt`, `GridPairEquivAt`, `PairCounterexampleAt`, `GridPairCounterexampleAt`, and `diagSpec` define the verified pair and single-kernel specifications:

$$
\text{diagSpec}(\text{mat}, R, C, S, L)[i] =
\begin{cases}
\text{mat}[i \cdot (S + 1)] & \text{if } i < R \land i < C \\
0 & \text{otherwise}
\end{cases}
$$

## Checked Lean 4 Proof Inventory

All Lean modules compile under `leanprover/lean4:v4.23.0` with zero `sorry` and zero custom `axiom` declarations.

| Case / Module | Verdict Model | Emitted Concrete Checks (`VerifyTask.lean`) | Curated Symbolic / Parametric Lean Theorems (`LinalgVerify.*`) |
|---|---|---|---|
| `DenoteLemmas` | Universal meta-theorem | Linked via `curatedOrderIndependent` | `denoteGrid_merge_order_independent` ($\forall$ `es1 ≈ es2` with `separated es1`) |
| `flagos_flaggems_add` | `SAFE_AND_EQUIVALENT` | `emitted_finite_probe_equiv` | `FlagOSAdd.universal_denote_equiv`, `FlagOSAdd.parametric_grid_denote_equiv` ($\forall N, gx$), `FlagOSAdd.denote_2core_equiv`, `data_race_caught`, `undef_escape_caught`, `asc_memref_bounds_safe` |
| `flagos_flaggems_abs` | `SAFE_AND_EQUIVALENT` | `emitted_finite_probe_equiv` | `FlagOSAbs.universal_denote_equiv`, `FlagOSAbs.parametric_grid_denote_equiv` ($\forall N, gx$, all $x \in \text{FVal}$ via `separated_1d_of_key_partition`) |
| `flagos_flaggems_sub` | `SAFE_AND_EQUIVALENT` | `emitted_finite_probe_equiv` | `FlagOSSub.universal_denote_equiv`, `FlagOSSub.parametric_grid_denote_equiv` ($\forall N, gx$, all $x, y \in \text{FVal}$) |
| `flagos_flaggems_clamp` | `COUNTEREXAMPLE_OUTPUT_DIFF` | `emitted_finite_probe_equiv`, `emitted_nan_probe_diff` | `FlagOSClamp.denote_finite_equiv`, `FlagOSClamp.parametric_grid_finite_equiv` ($\forall N, gx$ finite `QVal`), `FlagOSClamp.denote_nan_counterexample` |
| `flagos_ascend_diag` | `SAFE_AND_EQUIVALENT` (Proved) | `emitted_finite_probe_equiv` | `FlagOSDiagAscend.denote_diag_pair_equiv`, `FlagOSDiagAscend.denote_before_diag_matches_spec`, `FlagOSDiagAscend.parametric_diag_read_in_bounds` ($\forall R, C, S, \text{pidx}, k$) |
| `flagos_ascend_diag_oob_bug` | `BOUNDS_VIOLATION` (Falsified) | `emitted_before_safe`, `emitted_after_oob_caught` | `FlagOSDiagOobBug.denote_before_diag_safe`, `FlagOSDiagOobBug.denote_after_oob_caught`, `FlagOSDiagOobBug.unguarded_c128_oob_witness` |
| `flagos_loop_tiled_add` | `SAFE_AND_EQUIVALENT` | `emitted_finite_probe_equiv` | `FlagOSLoopAdd.parametric_loop_grid_equiv` (Deep `denoteGridOutput`, lockstep `runForTrips_rel`, $\forall N, gx > 0$), `FlagOSLoopAdd.universal_denote_equiv` |
| `flagos_loop_reduce_max` | `COUNTEREXAMPLE_OUTPUT_DIFF` | `emitted_finite_probe_equiv`, `emitted_nan_probe_diff` | `FlagOSLoopReduceMax.parametric_loop_finite_equiv` ($\forall k$ finite `4*k` `QVal` array), `FlagOSLoopReduceMax.denote_nan_counterexample` (`N = 8` NaN loss) |
| `flagos_multicore_race_bug` | `DATA_RACE` | `emitted_multicore_after_race_caught` | `FlagOSMulticoreRace.denote_before_2core_safe`, `FlagOSMulticoreRace.denote_after_2core_race_caught` |
