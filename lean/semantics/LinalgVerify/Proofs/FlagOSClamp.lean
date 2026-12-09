/-
  Machine-checked Lean 4 proofs for `flagos_flaggems_clamp` (Huawei Ascend MLIR Linalg IR).
  Binds the deep-embedded `beforeKernel` and `afterKernel` ASTs directly via `denoteGridOutput`
  to symbolic shallow specifications (`clampBeforeOut`, `clampAfterOut`):
    1. Concrete IEEE-754 counterexample (`denote_nan_counterexample`): `before` preserves `NaN`
       (`cmpf une` + `select`), whereas `after` (`arith.maxnumf`/`arith.minnumf`) returns `-0.5`.
    2. Universal finite-input equivalence (`denote_finite_equiv`): for ALL finite rationals
       `q0, q1, q2 : QVal`, `denoteGridOutput` of `beforeKernel` and `afterKernel` agree elementwise.
-/

import LinalgVerify.Generated.FlagOSClamp
import LinalgVerify.DenoteLemmas

namespace LinalgVerify.Proofs.FlagOSClamp

open LinalgVerify

abbrev beforeKernel : KernelFunc := LinalgVerify.Generated.FlagOSClamp.beforeKernel
abbrev afterKernel : KernelFunc := LinalgVerify.Generated.FlagOSClamp.afterKernel

def beforeBaseEnv : Env := [
  (0, .view { bufId := 0, offset := 0, sizes := [4], strides := [1] }),
  (1, .view { bufId := 1, offset := 0, sizes := [4], strides := [1] }),
  (2, .view { bufId := 2, offset := 0, sizes := [3], strides := [1] }),
  (3, .view { bufId := 3, offset := 0, sizes := [3], strides := [1] }),
  (4, .scalar (.i32 3)),
  (5, .scalar (.i32 1)),
  (6, .scalar (.i32 1)),
  (7, .scalar (.i32 1)),
  (8, .scalar (.i32 0)),
  (9, .scalar (.i32 0)),
  (10, .scalar (.i32 0))
]

def afterBaseEnv : Env := [
  (0, .view { bufId := 0, offset := 0, sizes := [4], strides := [1] }),
  (1, .view { bufId := 1, offset := 0, sizes := [4], strides := [1] }),
  (2, .view { bufId := 2, offset := 0, sizes := [3], strides := [1] }),
  (3, .scalar (.f32 (.finite QVal.negHalf))),
  (4, .scalar (.f32 (.finite QVal.half))),
  (5, .view { bufId := 3, offset := 0, sizes := [3], strides := [1] }),
  (6, .scalar (.i32 3)),
  (7, .scalar (.i32 0)),
  (8, .scalar (.i32 1)),
  (9, .scalar (.i32 1)),
  (10, .scalar (.i32 1)),
  (11, .scalar (.i32 0)),
  (12, .scalar (.i32 0)),
  (13, .scalar (.i32 0))
]

def mkClampStore (x0 x1 x2 : FVal) : BufferStore := [
  (0, List.replicate 4 (.i32 0)),
  (1, List.replicate 4 (.i32 0)),
  (2, [.f32 x0, .f32 x1, .f32 x2]),
  (3, List.replicate 3 (.f32 FVal.zero))
]

def clampBeforeOut (x0 x1 x2 : FVal) : List ElemVal :=
  [.f32 (FVal.clampSelect (.finite QVal.negHalf) (.finite QVal.half) x0),
   .f32 (FVal.clampSelect (.finite QVal.negHalf) (.finite QVal.half) x1),
   .f32 (FVal.clampSelect (.finite QVal.negHalf) (.finite QVal.half) x2)]

def clampAfterOut (x0 x1 x2 : FVal) : List ElemVal :=
  [.f32 (FVal.clampMaxMinNum (.finite QVal.negHalf) (.finite QVal.half) x0),
   .f32 (FVal.clampMaxMinNum (.finite QVal.negHalf) (.finite QVal.half) x1),
   .f32 (FVal.clampMaxMinNum (.finite QVal.negHalf) (.finite QVal.half) x2)]

theorem denote_before_eq_shallow (x0 x1 x2 : FVal) :
    denoteGridOutput beforeKernel { gx := 1, gy := 1, gz := 1 }
      (bindCorePid beforeBaseEnv 8 9 10) (mkClampStore x0 x1 x2) 3
    = .ok (clampBeforeOut x0 x1 x2) := by
  rfl

theorem denote_after_eq_shallow (x0 x1 x2 : FVal) :
    denoteGridOutput afterKernel { gx := 1, gy := 1, gz := 1 }
      (bindCorePid afterBaseEnv 11 12 13) (mkClampStore x0 x1 x2) 3
    = .ok (clampAfterOut x0 x1 x2) := by
  rfl

theorem nan_counterexample_diff :
    ¬ listEquiv (clampBeforeOut .nan FVal.zero FVal.zero)
                (clampAfterOut .nan FVal.zero FVal.zero) := by
  rw [← listBeq_true_iff_listEquiv]
  decide

theorem finite_inputs_equivalent (q0 q1 q2 : QVal) :
    listEquiv (clampBeforeOut (.finite q0) (.finite q1) (.finite q2))
              (clampAfterOut (.finite q0) (.finite q1) (.finite q2)) := by
  have hle : QVal.ble QVal.negHalf QVal.half = true := by decide
  refine ⟨FVal.clamp_finite_equiv _ _ q0 hle, ?_⟩
  refine ⟨FVal.clamp_finite_equiv _ _ q1 hle, ?_⟩
  exact ⟨FVal.clamp_finite_equiv _ _ q2 hle, trivial⟩

theorem denote_finite_equiv (q0 q1 q2 : QVal) :
    GridPairEquivAt beforeKernel afterKernel
      { gx := 1, gy := 1, gz := 1 } { gx := 1, gy := 1, gz := 1 }
      (bindCorePid beforeBaseEnv 8 9 10) (bindCorePid afterBaseEnv 11 12 13)
      (mkClampStore (.finite q0) (.finite q1) (.finite q2)) 3 := by
  refine ⟨clampBeforeOut (.finite q0) (.finite q1) (.finite q2),
          clampAfterOut (.finite q0) (.finite q1) (.finite q2), ?_, ?_, ?_⟩
  · exact denote_before_eq_shallow (.finite q0) (.finite q1) (.finite q2)
  · exact denote_after_eq_shallow (.finite q0) (.finite q1) (.finite q2)
  · exact finite_inputs_equivalent q0 q1 q2

theorem denote_nan_counterexample :
    GridPairCounterexampleAt beforeKernel afterKernel
      { gx := 1, gy := 1, gz := 1 } { gx := 1, gy := 1, gz := 1 }
      (bindCorePid beforeBaseEnv 8 9 10) (bindCorePid afterBaseEnv 11 12 13)
      (mkClampStore .nan FVal.zero FVal.zero) 3 := by
  refine ⟨clampBeforeOut .nan FVal.zero FVal.zero,
          clampAfterOut .nan FVal.zero FVal.zero, ?_, ?_, nan_counterexample_diff⟩
  · exact denote_before_eq_shallow .nan FVal.zero FVal.zero
  · exact denote_after_eq_shallow .nan FVal.zero FVal.zero

/-- Parametric length-`N` base environments for arbitrary-shape grid equivalence. -/
def beforeBaseEnvOfLen (cap : Nat) : Env := [
  (0, .view { bufId := 0, offset := 0, sizes := [4], strides := [1] }),
  (1, .view { bufId := 1, offset := 0, sizes := [4], strides := [1] }),
  (2, .view { bufId := 2, offset := 0, sizes := [cap], strides := [1] }),
  (3, .view { bufId := 3, offset := 0, sizes := [cap], strides := [1] }),
  (4, .scalar (.i32 (Int.ofNat cap))),
  (5, .scalar (.i32 1)),
  (6, .scalar (.i32 1)),
  (7, .scalar (.i32 1)),
  (8, .scalar (.i32 0)),
  (9, .scalar (.i32 0)),
  (10, .scalar (.i32 0))
]

def afterBaseEnvOfLen (cap gx : Nat) : Env := [
  (0, .view { bufId := 0, offset := 0, sizes := [4], strides := [1] }),
  (1, .view { bufId := 1, offset := 0, sizes := [4], strides := [1] }),
  (2, .view { bufId := 2, offset := 0, sizes := [cap], strides := [1] }),
  (3, .scalar (.f32 (.finite QVal.negHalf))),
  (4, .scalar (.f32 (.finite QVal.half))),
  (5, .view { bufId := 3, offset := 0, sizes := [cap], strides := [1] }),
  (6, .scalar (.i32 (Int.ofNat cap))),
  (7, .scalar (.i32 (Int.ofNat cap))),
  (8, .scalar (.i32 1)),
  (9, .scalar (.i32 1)),
  (10, .scalar (.i32 (Int.ofNat gx))),
  (11, .scalar (.i32 0)),
  (12, .scalar (.i32 0)),
  (13, .scalar (.i32 0))
]

def mkClampGridStore (xs : List ElemVal) (outLen : Nat) : BufferStore := [
  (0, List.replicate 4 (.i32 0)),
  (1, List.replicate 4 (.i32 0)),
  (2, xs),
  (3, List.replicate outLen (.f32 FVal.zero))
]

def beforeKernelOfLen (N : Nat) : KernelFunc :=
  { beforeKernel with body := .constInt 11 (Int.ofNat N) true :: beforeKernel.body.tail! }

def beforeCoreEffectSpec (N : Nat) (xs : List FVal) (c : CoreId) : CoreEffect :=
  let base := 4 * c.px
  let sz := tile4Len base N
  let xTile := (xs.drop base).take sz
  let outVals := xTile.map (fun x => ElemVal.f32 (FVal.clampSelect (.finite QVal.negHalf) (.finite QVal.half) x))
  let vIn : MemRefView := { bufId := 2, offset := Int.ofNat base, sizes := [sz], strides := [1] }
  let vOut : MemRefView := { bufId := 3, offset := Int.ofNat base, sizes := [sz], strides := [1] }
  { coreIdx := c.px
  , reads := vIn.addrs1D
  , writes := recordViewWrites vOut outVals [] }

def afterCoreEffectSpec (N : Nat) (xs : List FVal) (c : CoreId) : CoreEffect :=
  let base := 4 * c.px
  let sz := tile4Len base N
  let xTile := (xs.drop base).take sz
  let outVals := xTile.map (fun x => ElemVal.f32 (FVal.clampMaxMinNum (.finite QVal.negHalf) (.finite QVal.half) x))
  let vIn : MemRefView := { bufId := 2, offset := Int.ofNat base, sizes := [sz], strides := [1] }
  let vOut : MemRefView := { bufId := 3, offset := Int.ofNat base, sizes := [sz], strides := [1] }
  { coreIdx := c.px
  , reads := vIn.addrs1D
  , writes := recordViewWrites vOut outVals [] }

private theorem before_core_denote_sz0 (N px : Nat) (gm0 : BufferStore)
    {xs outBuf : List ElemVal} (hgm2 : gm0.find? 2 = some xs) (hgm3 : gm0.find? 3 = some outBuf)
    (hsz : tile4Len (4 * px) N = 0) :
    denoteCore (beforeKernelOfLen N) px (bindCorePid (beforeBaseEnvOfLen N) 8 9 10 ⟨px, 0, 0⟩) gm0 =
    .ok { coreIdx := px, reads := [], writes := [] } := by
  have hmul : (Int.ofNat px) * 4 = Int.ofNat (4 * px) := by simp [Int.mul_comm]
  have hsplit : (beforeKernelOfLen N).body =
      (beforeKernelOfLen N).body.take 16 ++
      ((beforeKernelOfLen N).body.drop 16).take 2 ++
      [.memrefCopy 27 28] ++
      ((beforeKernelOfLen N).body.drop 19).take 12 ++
      [.bufMaterialize 39 40, .ret] := rfl
  unfold denoteCore
  rw [hsplit]
  dsimp only [beforeKernelOfLen, beforeKernel, LinalgVerify.Generated.FlagOSClamp.beforeKernel, List.tail!, List.drop, List.take]
  repeat rw [denoteStmts_append]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [evalScalarBin_muli, hmul, evalScalarBin_addi, before_tile_len_eq (4 * px) N, hsz]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_zero _ 27 28 (Int.ofNat (4 * px)) rfl rfl rfl hgm2 rfl)]
  dsimp only
  have hub1000 : BufferStore.update [(1000, List.replicate 4 ElemVal.undef)] 1000 (List.replicate 4 ElemVal.undef) =
      [(1000, List.replicate 4 ElemVal.undef)] := rfl
  rw [hub1000]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  apply match_denoteStmts_materialize_ret_zero px _ 39 40 (Int.ofNat (4 * px))
  · rfl
  · rfl
  · rfl
  · exact hgm3
  · rfl

private theorem before_core_denote_eq (N : Nat) (xs : List FVal)
    (hxs : xs.length = N) (c : CoreId) (hc : c.py = 0 ∧ c.pz = 0) :
    denoteCore (beforeKernelOfLen N) c.px (bindCorePid (beforeBaseEnvOfLen N) 8 9 10 c)
      (mkClampGridStore (xs.map ElemVal.f32) N) =
    .ok (beforeCoreEffectSpec N xs c) := by
  rcases c with ⟨px, py, pz⟩
  rcases hc with ⟨rfl, rfl⟩
  let sz := tile4Len (4 * px) N
  have hle4 : sz ≤ 4 := tile4Len_le4 (4 * px) N
  by_cases hsz0 : sz = 0
  · have h := before_core_denote_sz0 N px (mkClampGridStore (xs.map ElemVal.f32) N) rfl rfl hsz0
    simpa [beforeCoreEffectSpec, sz, hsz0, recordViewWrites, recordViewWritesAux, MemRefView.addrs1D, MemRefView.addrs1DAux] using h
  have hbounds : 4 * px + sz ≤ N := tile4Len_pos_bounds (by omega)
  have hmul : (Int.ofNat px) * 4 = Int.ofNat (4 * px) := by simp [Int.mul_comm]
  let gm0 := mkClampGridStore (xs.map ElemVal.f32) N
  have hgm2 : gm0.find? 2 = some (xs.map ElemVal.f32) := rfl
  have hgm3 : gm0.find? 3 = some (List.replicate N (.f32 FVal.zero)) := rfl
  let xTile := (xs.drop (4 * px)).take sz
  have hxlen : xTile.length = sz := by simp [xTile, List.length_take, List.length_drop]; omega
  have hxtpad : (padTile4 (xTile.map ElemVal.f32)).length = 4 := padTile4_length (by simp [hxlen]; exact hle4)
  have hsplit : (beforeKernelOfLen N).body =
      (beforeKernelOfLen N).body.take 16 ++
      ((beforeKernelOfLen N).body.drop 16).take 2 ++
      [.memrefCopy 27 28] ++
      ((beforeKernelOfLen N).body.drop 19).take 12 ++
      [.bufMaterialize 39 40, .ret] := rfl
  dsimp only [beforeCoreEffectSpec]
  unfold denoteCore
  rw [hsplit]
  dsimp only [beforeKernelOfLen, beforeKernel, LinalgVerify.Generated.FlagOSClamp.beforeKernel, List.tail!, List.drop, List.take]
  repeat rw [denoteStmts_append]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [evalScalarBin_muli, hmul, evalScalarBin_addi, before_tile_len_eq (4 * px) N]
  simp only [show tile4Len (4 * px) N = sz from rfl]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [denoteStmts_singleton_false _ _ _ rfl
      (denoteStmt_memrefCopy_gm_to_ub4_pad _ 27 28 (4 * px) sz rfl rfl rfl hgm2 rfl (by omega) hle4)]
  dsimp only
  have hub_upd :
      BufferStore.update [(1000, List.replicate 4 ElemVal.undef)] 1000 (padTile4 (xTile.map ElemVal.f32)) =
      [(1000, padTile4 (xTile.map ElemVal.f32))] := rfl
  rw [hub_upd]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 29 22 rfl rfl hxtpad)]
  rw [denoteStmts_clampMaxSelect_pad4 _ 30 31 32 33 29 17 _ rfl rfl (by omega) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [denoteStmts_clampMinSelect_pad4 _ 34 35 36 37 33 18 _ rfl rfl (by simp [hxlen]; exact hle4) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_cons_false _ _ _ _ rfl
      (denoteStmt_tensorExtractSlice_pad4 _ 39 37 (.lit 0) (.var 26) sz rfl rfl rfl (by simp [hxlen]) hle4)]
  rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  let xs1 := xTile.map (fun x => FVal.select (FVal.cmpOgt x (FVal.finite { num := -1, den := 2 }) || FVal.cmpUne x x)
    x (FVal.finite { num := -1, den := 2 }))
  let xs2 := xs1.map (fun x => FVal.select (FVal.cmpOlt x (FVal.finite { num := 1, den := 2 }) || FVal.cmpUne x x)
    x (FVal.finite { num := 1, den := 2 }))
  have hxs2_len : xs2.length = sz := by simp [xs2, xs1, hxlen]
  have hmap : xs2.map ElemVal.f32 =
      xTile.map (fun x => ElemVal.f32 (FVal.clampSelect (.finite QVal.negHalf) (.finite QVal.half) x)) := by
    simp [xs2, xs1, List.map_map, Function.comp, FVal.clampSelect, QVal.negHalf, QVal.half]
  rw [← hmap]
  simp only [List.nil_append]
  apply match_denoteStmts_materialize_ret px _ 39 40 (4 * px) sz (xs2.map ElemVal.f32)
  · rfl
  · rfl
  · rfl
  · exact hgm3
  · simp [hxs2_len]
  · simp only [List.length_replicate]; exact hbounds
  · exact checkNoUndef_map_f32 _ _ _
  · rfl

private theorem after_core_denote_sz0 (N gx px : Nat) (gm0 : BufferStore)
    {xs outBuf : List ElemVal} (hgm2 : gm0.find? 2 = some xs) (hgm3 : gm0.find? 3 = some outBuf)
    (hsz : tile4Len (4 * px) N = 0) :
    denoteCore afterKernel px (bindCorePid (afterBaseEnvOfLen N gx) 11 12 13 ⟨px, 0, 0⟩) gm0 =
    .ok { coreIdx := px, reads := [], writes := [] } := by
  have hmul : (Int.ofNat px) * 4 = Int.ofNat (4 * px) := by simp [Int.mul_comm]
  have hsplit : afterKernel.body =
      afterKernel.body.take 22 ++
      (afterKernel.body.drop 22).take 2 ++
      [.memrefCopy 36 37] ++
      (afterKernel.body.drop 25).take 9 ++
      [.bufMaterialize 45 46, .ret] := rfl
  unfold denoteCore
  rw [hsplit]
  dsimp only [afterKernel, LinalgVerify.Generated.FlagOSClamp.afterKernel, List.drop, List.take]
  repeat rw [denoteStmts_append]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [evalScalarBin_muli, hmul, evalScalarBin_addi, after_tile_len_eq (4 * px) N, after_tile_offset_zero (4 * px), hsz]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_zero _ 36 37 (Int.ofNat (4 * px)) rfl rfl rfl hgm2 rfl)]
  dsimp only
  have hub1000 : BufferStore.update [(1000, List.replicate 4 ElemVal.undef)] 1000 (List.replicate 4 ElemVal.undef) =
      [(1000, List.replicate 4 ElemVal.undef)] := rfl
  rw [hub1000]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  apply match_denoteStmts_materialize_ret_zero px _ 45 46 (Int.ofNat (4 * px))
  · rfl
  · rfl
  · rfl
  · exact hgm3
  · rfl

private theorem after_core_denote_eq (N gx : Nat) (xs : List FVal)
    (hxs : xs.length = N) (c : CoreId) (hc : c.py = 0 ∧ c.pz = 0) :
    denoteCore afterKernel c.px (bindCorePid (afterBaseEnvOfLen N gx) 11 12 13 c)
      (mkClampGridStore (xs.map ElemVal.f32) N) =
    .ok (afterCoreEffectSpec N xs c) := by
  rcases c with ⟨px, py, pz⟩
  rcases hc with ⟨rfl, rfl⟩
  let sz := tile4Len (4 * px) N
  have hle4 : sz ≤ 4 := tile4Len_le4 (4 * px) N
  by_cases hsz0 : sz = 0
  · have h := after_core_denote_sz0 N gx px (mkClampGridStore (xs.map ElemVal.f32) N) rfl rfl hsz0
    simpa [afterCoreEffectSpec, sz, hsz0, recordViewWrites, recordViewWritesAux, MemRefView.addrs1D, MemRefView.addrs1DAux] using h
  have hbounds : 4 * px + sz ≤ N := tile4Len_pos_bounds (by omega)
  have hmul : (Int.ofNat px) * 4 = Int.ofNat (4 * px) := by simp [Int.mul_comm]
  let gm0 := mkClampGridStore (xs.map ElemVal.f32) N
  have hgm2 : gm0.find? 2 = some (xs.map ElemVal.f32) := rfl
  have hgm3 : gm0.find? 3 = some (List.replicate N (.f32 FVal.zero)) := rfl
  let xTile := (xs.drop (4 * px)).take sz
  have hxlen : xTile.length = sz := by simp [xTile, List.length_take, List.length_drop]; omega
  have hxtpad : (padTile4 (xTile.map ElemVal.f32)).length = 4 := padTile4_length (by simp [hxlen]; exact hle4)
  have hsplit : afterKernel.body =
      afterKernel.body.take 22 ++
      (afterKernel.body.drop 22).take 2 ++
      [.memrefCopy 36 37] ++
      (afterKernel.body.drop 25).take 9 ++
      [.bufMaterialize 45 46, .ret] := rfl
  dsimp only [afterCoreEffectSpec]
  unfold denoteCore
  rw [hsplit]
  dsimp only [afterKernel, LinalgVerify.Generated.FlagOSClamp.afterKernel, List.drop, List.take]
  repeat rw [denoteStmts_append]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [evalScalarBin_muli, hmul, evalScalarBin_addi, after_tile_len_eq (4 * px) N, after_tile_offset_zero (4 * px)]
  simp only [show tile4Len (4 * px) N = sz from rfl]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [denoteStmts_singleton_false _ _ _ rfl
      (denoteStmt_memrefCopy_gm_to_ub4_pad _ 36 37 (4 * px) sz rfl rfl rfl hgm2 rfl (by omega) hle4)]
  dsimp only
  have hub_upd :
      BufferStore.update [(1000, List.replicate 4 ElemVal.undef)] 1000 (padTile4 (xTile.map ElemVal.f32)) =
      [(1000, padTile4 (xTile.map ElemVal.f32))] := rfl
  rw [hub_upd]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 38 22 rfl rfl hxtpad)]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorBin_pad4_fillLeft _ 41 .maxnumf 40 38 rfl rfl (by omega))]
  rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorBin_pad4_fillLeft _ 43 .minnumf 42 41 rfl rfl (by simp [hxlen]; exact hle4))]
  rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_cons_false _ _ _ _ rfl
      (denoteStmt_tensorExtractSlice_pad4 _ 45 43 (.var 32) (.var 35) sz rfl rfl rfl (by simp [hxlen]) hle4)]
  rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  have hmap : ((xTile.map (evalTensorBin .maxnumf (.finite QVal.negHalf))).map (evalTensorBin .minnumf (.finite QVal.half))).map ElemVal.f32 =
      xTile.map (fun x => ElemVal.f32 (FVal.clampMaxMinNum (.finite QVal.negHalf) (.finite QVal.half) x)) := by
    simp [List.map_map, Function.comp, evalTensorBin, FVal.clampMaxMinNum]
  rw [← hmap]
  simp only [List.nil_append]
  apply match_denoteStmts_materialize_ret px _ 45 46 (4 * px) sz
    (((xTile.map (evalTensorBin .maxnumf (.finite QVal.negHalf))).map (evalTensorBin .minnumf (.finite QVal.half))).map ElemVal.f32)
  · rfl
  · rfl
  · rfl
  · exact hgm3
  · simp [hxlen]
  · simp only [List.length_replicate]; exact hbounds
  · exact checkNoUndef_map_f32 _ _ _
  · rfl

private theorem recordViewWrites_listRel_equiv (v : MemRefView) (ws1 ws2 : List (Addr × ElemVal))
    {k : Nat} (xs1 xs2 : List ElemVal)
    (hws : ListRel (fun w1 w2 => w1.1 = w2.1 ∧ elemEquiv w1.2 w2.2) ws1 ws2)
    (h1 : k ≤ xs1.length) (h2 : k ≤ xs2.length)
    (hle : ∀ i < k, ∃ u1 u2, xs1[i]? = some u1 ∧ xs2[i]? = some u2 ∧ elemEquiv u1 u2) :
    ListRel (fun w1 w2 => w1.1 = w2.1 ∧ elemEquiv w1.2 w2.2)
      (recordViewWritesAux v xs1 k ws1) (recordViewWritesAux v xs2 k ws2) := by
  have hupsert_rel : ∀ (l1 l2 : List (Addr × ElemVal)) (a : Addr) {v1 v2 : ElemVal},
      ListRel (fun w1 w2 => w1.1 = w2.1 ∧ elemEquiv w1.2 w2.2) l1 l2 →
      elemEquiv v1 v2 →
      ListRel (fun w1 w2 => w1.1 = w2.1 ∧ elemEquiv w1.2 w2.2) (upsertWrite l1 a v1) (upsertWrite l2 a v2) := by
    intro l1 l2 a v1 v2 hl hv
    induction hl with
    | nil => exact ListRel.cons ⟨rfl, hv⟩ ListRel.nil
    | @cons p1 p2 r1 r2 hp _ ih =>
        rcases p1 with ⟨a1, u1⟩
        rcases p2 with ⟨a2, u2⟩
        simp only at hp
        rcases hp with ⟨rfl, hpu⟩
        unfold upsertWrite
        split
        · exact ListRel.cons ⟨rfl, hv⟩ ‹_›
        · exact ListRel.cons ⟨rfl, hpu⟩ ih
  induction k generalizing xs1 xs2 with
  | zero => exact hws
  | succ n ih =>
      unfold recordViewWritesAux
      rcases hle n (Nat.lt_succ_self n) with ⟨u1, u2, hu1, hu2, hue⟩
      have ih' := ih xs1 xs2 (by omega) (by omega) (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      apply hupsert_rel _ _ _ ih'
      rw [hu1, hu2]
      exact hue

private theorem clamp_list_equiv_at (qs : List QVal) (i : Nat) (hi : i < qs.length) :
    let xs1 := qs.map (fun q => ElemVal.f32 (FVal.clampSelect (.finite QVal.negHalf) (.finite QVal.half) (.finite q)))
    let xs2 := qs.map (fun q => ElemVal.f32 (FVal.clampMaxMinNum (.finite QVal.negHalf) (.finite QVal.half) (.finite q)))
    ∃ u1 u2, xs1[i]? = some u1 ∧ xs2[i]? = some u2 ∧ elemEquiv u1 u2 := by
  refine ⟨ElemVal.f32 (FVal.clampSelect (.finite QVal.negHalf) (.finite QVal.half) (.finite qs[i])),
          ElemVal.f32 (FVal.clampMaxMinNum (.finite QVal.negHalf) (.finite QVal.half) (.finite qs[i])),
          by simp [hi], by simp [hi], ?_⟩
  have hle : QVal.ble QVal.negHalf QVal.half = true := by decide
  exact FVal.clamp_finite_equiv _ _ qs[i] hle

theorem parametric_grid_finite_equiv (N gx : Nat) (xs : List QVal) (hxs : xs.length = N) :
    GridPairEquivAt (beforeKernelOfLen N) afterKernel
      { gx := gx, gy := 1, gz := 1 } { gx := gx, gy := 1, gz := 1 }
      (bindCorePid (beforeBaseEnvOfLen N) 8 9 10)
      (bindCorePid (afterBaseEnvOfLen N gx) 11 12 13)
      (mkClampGridStore (xs.map (fun q => ElemVal.f32 (.finite q))) N) 3 := by
  let fxs := xs.map FVal.finite
  have hfxs : fxs.length = N := by simp [fxs, hxs]
  have hfmap : fxs.map ElemVal.f32 = xs.map (fun q => ElemVal.f32 (.finite q)) := by
    simp [fxs, List.map_map, Function.comp]
  let gm0 := mkClampGridStore (xs.map (fun q => ElemVal.f32 (.finite q))) N
  let grid : GridDim := { gx := gx, gy := 1, gz := 1 }
  have hc_grid : ∀ c ∈ grid.allCores, c.py = 0 ∧ c.pz = 0 := by
    intro c hc
    rw [GridDim.allCores_1d, List.mem_map] at hc
    rcases hc with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl⟩
  have hB : ∀ c ∈ grid.allCores,
      denoteCore (beforeKernelOfLen N) (grid.linearId c) (bindCorePid (beforeBaseEnvOfLen N) 8 9 10 c) gm0 =
      .ok (beforeCoreEffectSpec N fxs c) := by
    intro c hc
    rcases hc_grid c hc with ⟨hpy, hpz⟩
    have hlin : grid.linearId c = c.px := by simp [GridDim.linearId, grid, hpy, hpz]
    rw [hlin]
    simpa only [gm0, ← hfmap] using before_core_denote_eq N fxs hfxs c ⟨hpy, hpz⟩
  have hA : ∀ c ∈ grid.allCores,
      denoteCore afterKernel (grid.linearId c) (bindCorePid (afterBaseEnvOfLen N gx) 11 12 13 c) gm0 =
      .ok (afterCoreEffectSpec N fxs c) := by
    intro c hc
    rcases hc_grid c hc with ⟨hpy, hpz⟩
    have hlin : grid.linearId c = c.px := by simp [GridDim.linearId, grid, hpy, hpz]
    rw [hlin]
    simpa only [gm0, ← hfmap] using after_core_denote_eq N gx fxs hfxs c ⟨hpy, hpz⟩
  have hpartB : ∀ c ∈ grid.allCores,
      (∀ a ∈ (beforeCoreEffectSpec N fxs c).reads, a.1 ≠ 3) ∧
      (∀ a ∈ (beforeCoreEffectSpec N fxs c).writeAddrs, a.1 = 3 ∧ a.2 / 4 = c.px) := by
    intro c _
    refine ⟨?_, ?_⟩
    · intro a ha
      have hb := addrs1D_mem_bufId rfl ⟨4 * c.px, rfl⟩ ha; dsimp only at hb; rw [hb]; decide
    · apply writeAddrs_mem_of_writes
      intro w hw
      have hw' := recordViewWrites_mem_addr (off := 4 * c.px) rfl rfl hw
      rcases hw' with hnil | ⟨hb, hlo, hhi⟩
      · cases hnil
      · have hsz4 : tile4Len (4 * c.px) N ≤ 4 := tile4Len_le4 _ _
        simp only [MemRefView.size1D] at hhi
        exact ⟨hb, by omega⟩
  have hpartA : ∀ c ∈ grid.allCores,
      (∀ a ∈ (afterCoreEffectSpec N fxs c).reads, a.1 ≠ 3) ∧
      (∀ a ∈ (afterCoreEffectSpec N fxs c).writeAddrs, a.1 = 3 ∧ a.2 / 4 = c.px) := by
    intro c _
    refine ⟨?_, ?_⟩
    · intro a ha
      have hb := addrs1D_mem_bufId rfl ⟨4 * c.px, rfl⟩ ha; dsimp only at hb; rw [hb]; decide
    · apply writeAddrs_mem_of_writes
      intro w hw
      have hw' := recordViewWrites_mem_addr (off := 4 * c.px) rfl rfl hw
      rcases hw' with hnil | ⟨hb, hlo, hhi⟩
      · cases hnil
      · have hsz4 : tile4Len (4 * c.px) N ≤ 4 := tile4Len_le4 _ _
        simp only [MemRefView.size1D] at hhi
        exact ⟨hb, by omega⟩
  have hsepB : separated (grid.allCores.map (beforeCoreEffectSpec N fxs)) = true :=
    separated_1d_of_key_partition gx (beforeCoreEffectSpec N fxs) 3 (fun a => a.2 / 4) hpartB
  have hsepA : separated (grid.allCores.map (afterCoreEffectSpec N fxs)) = true :=
    separated_1d_of_key_partition gx (afterCoreEffectSpec N fxs) 3 (fun a => a.2 / 4) hpartA
  have hw_eq : ∀ c ∈ grid.allCores,
      ListRel (fun w1 w2 => w1.1 = w2.1 ∧ elemEquiv w1.2 w2.2)
        (beforeCoreEffectSpec N fxs c).writes (afterCoreEffectSpec N fxs c).writes := by
    intro c _
    dsimp only [beforeCoreEffectSpec, afterCoreEffectSpec, recordViewWrites]
    let qsTile := (xs.drop (4 * c.px)).take (tile4Len (4 * c.px) N)
    have hftile : (fxs.drop (4 * c.px)).take (tile4Len (4 * c.px) N) = qsTile.map FVal.finite := by
      simp [fxs, qsTile, List.map_drop, List.map_take]
    rw [hftile]
    simp only [MemRefView.size1D, List.map_map]
    by_cases hsz0 : tile4Len (4 * c.px) N = 0
    · simp [hsz0, recordViewWritesAux, ListRel.nil]
    have hbounds : 4 * c.px + tile4Len (4 * c.px) N ≤ N := tile4Len_pos_bounds (by omega)
    have hqtlen : qsTile.length = tile4Len (4 * c.px) N := by
      simp [qsTile, List.length_take, List.length_drop, hxs]; omega
    refine recordViewWrites_listRel_equiv _ [] [] _ _ ListRel.nil
      (by simp [hqtlen]) (by simp [hqtlen]) ?_
    intro i hi
    rw [← hqtlen] at hi
    exact clamp_list_equiv_at qsTile i hi
  exact denoteGridOutput_equiv_of_core_writes_equiv (beforeKernelOfLen N) afterKernel grid
    (bindCorePid (beforeBaseEnvOfLen N) 8 9 10)
    (bindCorePid (afterBaseEnvOfLen N gx) 11 12 13)
    gm0 3 (initBuf := List.replicate N (.f32 FVal.zero)) rfl
    (beforeCoreEffectSpec N fxs) (afterCoreEffectSpec N fxs)
    hB hA hsepB hsepA hw_eq

end LinalgVerify.Proofs.FlagOSClamp
