/-
  Machine-checked Lean 4 proof for `flagos_flaggems_abs` (Huawei Ascend MLIR Linalg IR).
  Proves Deep -> Shallow equivalence and parametric `(N, gx)` full-grid equivalence
  directly on `Generated.FlagOSAbs.{beforeKernel,afterKernel}` via `denoteGridOutput`.
-/

import LinalgVerify.Generated.FlagOSAbs
import LinalgVerify.DenoteLemmas

namespace LinalgVerify.Proofs.FlagOSAbs

open LinalgVerify

abbrev beforeKernel : KernelFunc := LinalgVerify.Generated.FlagOSAbs.beforeKernel
abbrev afterKernel : KernelFunc := LinalgVerify.Generated.FlagOSAbs.afterKernel

def beforeBaseEnv (cap : Nat) : Env := [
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

def afterBaseEnv (cap gx : Nat) : Env := [
  (0, .view { bufId := 0, offset := 0, sizes := [4], strides := [1] }),
  (1, .view { bufId := 1, offset := 0, sizes := [4], strides := [1] }),
  (2, .view { bufId := 2, offset := 0, sizes := [cap], strides := [1] }),
  (3, .view { bufId := 3, offset := 0, sizes := [cap], strides := [1] }),
  (4, .scalar (.i32 (Int.ofNat cap))),
  (5, .scalar (.i32 (Int.ofNat cap))),
  (6, .scalar (.i32 1)),
  (7, .scalar (.i32 1)),
  (8, .scalar (.i32 (Int.ofNat gx))),
  (9, .scalar (.i32 0)),
  (10, .scalar (.i32 0)),
  (11, .scalar (.i32 0))
]

def mkAbsStore (xs : List ElemVal) (outLen : Nat) : BufferStore := [
  (0, List.replicate 4 (.i32 0)),
  (1, List.replicate 4 (.i32 0)),
  (2, xs),
  (3, List.replicate outLen (.f32 FVal.zero))
]

def absBeforeOut (x0 x1 x2 : FVal) : List ElemVal :=
  [.f32 (FVal.abs x0), .f32 (FVal.abs x1), .f32 (FVal.abs x2)]

def absAfterOut (x0 x1 x2 : FVal) : List ElemVal :=
  [.f32 (FVal.abs x0), .f32 (FVal.abs x1), .f32 (FVal.abs x2)]

theorem universal_symbolic_equiv (x0 x1 x2 : FVal) :
    absBeforeOut x0 x1 x2 = absAfterOut x0 x1 x2 :=
  rfl

theorem denote_before_eq_shallow (x0 x1 x2 : FVal) :
    denoteGridOutput beforeKernel { gx := 1, gy := 1, gz := 1 }
      (bindCorePid (beforeBaseEnv 3) 8 9 10)
      (mkAbsStore [.f32 x0, .f32 x1, .f32 x2] 3) 3
    = .ok (absBeforeOut x0 x1 x2) := by
  rfl

theorem denote_after_eq_shallow (x0 x1 x2 : FVal) :
    denoteGridOutput afterKernel { gx := 1, gy := 1, gz := 1 }
      (bindCorePid (afterBaseEnv 3 1) 9 10 11)
      (mkAbsStore [.f32 x0, .f32 x1, .f32 x2] 3) 3
    = .ok (absAfterOut x0 x1 x2) := by
  rfl

theorem universal_denote_equiv (x0 x1 x2 : FVal) :
    denoteGridOutput beforeKernel { gx := 1, gy := 1, gz := 1 }
      (bindCorePid (beforeBaseEnv 3) 8 9 10)
      (mkAbsStore [.f32 x0, .f32 x1, .f32 x2] 3) 3
    = denoteGridOutput afterKernel { gx := 1, gy := 1, gz := 1 }
      (bindCorePid (afterBaseEnv 3 1) 9 10 11)
      (mkAbsStore [.f32 x0, .f32 x1, .f32 x2] 3) 3 := by
  rw [denote_before_eq_shallow, denote_after_eq_shallow, universal_symbolic_equiv]

/-- Parametric length-`N` specialization of `beforeKernel`. -/
def beforeKernelOfLen (N : Nat) : KernelFunc :=
  { beforeKernel with body := .constInt 11 (Int.ofNat N) true :: beforeKernel.body.tail! }

def absCoreEffectSpec (N : Nat) (xs : List FVal) (c : CoreId) : CoreEffect :=
  let base := 4 * c.px
  let sz := tile4Len base N
  let xTile := (xs.drop base).take sz
  let outVals := xTile.map (fun x => ElemVal.f32 (FVal.abs x))
  let vIn : MemRefView := { bufId := 2, offset := Int.ofNat base, sizes := [sz], strides := [1] }
  let vOut : MemRefView := { bufId := 3, offset := Int.ofNat base, sizes := [sz], strides := [1] }
  { coreIdx := c.px
  , reads := vIn.addrs1D
  , writes := recordViewWrites vOut outVals [] }

private theorem before_core_denote_sz0 (N px : Nat) (gm0 : BufferStore)
    {xs outBuf : List ElemVal} (hgm2 : gm0.find? 2 = some xs) (hgm3 : gm0.find? 3 = some outBuf)
    (hsz : tile4Len (4 * px) N = 0) :
    denoteCore (beforeKernelOfLen N) px (bindCorePid (beforeBaseEnv N) 8 9 10 ⟨px, 0, 0⟩) gm0 =
    .ok { coreIdx := px, reads := [], writes := [] } := by
  have hmul : (Int.ofNat px) * 4 = Int.ofNat (4 * px) := by simp [Int.mul_comm]
  have hsplit : (beforeKernelOfLen N).body =
      (beforeKernelOfLen N).body.take 11 ++
      ((beforeKernelOfLen N).body.drop 11).take 2 ++
      [.memrefCopy 22 23] ++
      ((beforeKernelOfLen N).body.drop 14).take 5 ++
      [.bufMaterialize 27 28, .ret] := rfl
  unfold denoteCore
  rw [hsplit]
  dsimp only [beforeKernelOfLen, beforeKernel, LinalgVerify.Generated.FlagOSAbs.beforeKernel, List.tail!, List.drop, List.take]
  repeat rw [denoteStmts_append]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [evalScalarBin_muli, hmul, evalScalarBin_addi, before_tile_len_eq (4 * px) N, hsz]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_zero _ 22 23 (Int.ofNat (4 * px)) rfl rfl rfl hgm2 rfl)]
  dsimp only
  have hub1000 : BufferStore.update [(1000, List.replicate 4 ElemVal.undef)] 1000 (List.replicate 4 ElemVal.undef) =
      [(1000, List.replicate 4 ElemVal.undef)] := rfl
  rw [hub1000]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  apply match_denoteStmts_materialize_ret_zero px _ 27 28 (Int.ofNat (4 * px))
  · rfl
  · rfl
  · rfl
  · exact hgm3
  · rfl

private theorem before_core_denote_eq (N : Nat) (xs : List FVal)
    (hxs : xs.length = N) (c : CoreId) (hc : c.py = 0 ∧ c.pz = 0) :
    denoteCore (beforeKernelOfLen N) c.px (bindCorePid (beforeBaseEnv N) 8 9 10 c)
      (mkAbsStore (xs.map ElemVal.f32) N) =
    .ok (absCoreEffectSpec N xs c) := by
  rcases c with ⟨px, py, pz⟩
  rcases hc with ⟨rfl, rfl⟩
  let sz := tile4Len (4 * px) N
  have hle4 : sz ≤ 4 := tile4Len_le4 (4 * px) N
  by_cases hsz0 : sz = 0
  · have h := before_core_denote_sz0 N px (mkAbsStore (xs.map ElemVal.f32) N) rfl rfl hsz0
    simpa [absCoreEffectSpec, sz, hsz0, recordViewWrites, recordViewWritesAux, MemRefView.addrs1D, MemRefView.addrs1DAux] using h
  have hbounds : 4 * px + sz ≤ N := tile4Len_pos_bounds (by omega)
  have hmul : (Int.ofNat px) * 4 = Int.ofNat (4 * px) := by simp [Int.mul_comm]
  let gm0 := mkAbsStore (xs.map ElemVal.f32) N
  have hgm2 : gm0.find? 2 = some (xs.map ElemVal.f32) := rfl
  have hgm3 : gm0.find? 3 = some (List.replicate N (.f32 FVal.zero)) := rfl
  let xTile := (xs.drop (4 * px)).take sz
  have hxlen : xTile.length = sz := by simp [xTile, List.length_take, List.length_drop]; omega
  have hxtpad : (padTile4 (xTile.map ElemVal.f32)).length = 4 := padTile4_length (by simp [hxlen]; exact hle4)
  have hsplit : (beforeKernelOfLen N).body =
      (beforeKernelOfLen N).body.take 11 ++
      ((beforeKernelOfLen N).body.drop 11).take 2 ++
      [.memrefCopy 22 23] ++
      ((beforeKernelOfLen N).body.drop 14).take 5 ++
      [.bufMaterialize 27 28, .ret] := rfl
  dsimp only [absCoreEffectSpec]
  unfold denoteCore
  rw [hsplit]
  dsimp only [beforeKernelOfLen, beforeKernel, LinalgVerify.Generated.FlagOSAbs.beforeKernel, List.tail!, List.drop, List.take]
  repeat rw [denoteStmts_append]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [evalScalarBin_muli, hmul, evalScalarBin_addi, before_tile_len_eq (4 * px) N]
  change _ = _
  simp only [show tile4Len (4 * px) N = sz from rfl]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [denoteStmts_singleton_false _ _ _ rfl
      (denoteStmt_memrefCopy_gm_to_ub4_pad _ 22 23 (4 * px) sz rfl rfl rfl hgm2 rfl (by omega) hle4)]
  dsimp only
  have hub_upd :
      BufferStore.update [(1000, List.replicate 4 ElemVal.undef)] 1000 (padTile4 (xTile.map ElemVal.f32)) =
      [(1000, padTile4 (xTile.map ElemVal.f32))] := rfl
  rw [hub_upd]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 24 17 rfl rfl hxtpad)]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorAbsF_pad4 _ 25 24 rfl (by omega))]
  rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_cons_false _ _ _ _ rfl
      (denoteStmt_tensorExtractSlice_pad4 _ 27 25 (.lit 0) (.var 21) sz rfl rfl rfl (by simp [hxlen]) hle4)]
  rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  have hmap : (xTile.map FVal.abs).map ElemVal.f32 = xTile.map (fun x => ElemVal.f32 (FVal.abs x)) := by
    simp [List.map_map, Function.comp]
  rw [← hmap]
  simp only [List.nil_append]
  apply match_denoteStmts_materialize_ret px _ 27 28 (4 * px) sz ((xTile.map FVal.abs).map ElemVal.f32)
  · rfl
  · rfl
  · rfl
  · exact hgm3
  · simp [hxlen]
  · simp only [List.length_replicate]; exact hbounds
  · exact checkNoUndef_map_f32 _ _ _
  · rfl

private theorem after_core_denote_sz0 (N gx px : Nat) (gm0 : BufferStore)
    {xs outBuf : List ElemVal} (hgm2 : gm0.find? 2 = some xs) (hgm3 : gm0.find? 3 = some outBuf)
    (hsz : tile4Len (4 * px) N = 0) :
    denoteCore afterKernel px (bindCorePid (afterBaseEnv N gx) 9 10 11 ⟨px, 0, 0⟩) gm0 =
    .ok { coreIdx := px, reads := [], writes := [] } := by
  have hmul : (Int.ofNat px) * 4 = Int.ofNat (4 * px) := by simp [Int.mul_comm]
  have hsplit : afterKernel.body =
      afterKernel.body.take 22 ++
      (afterKernel.body.drop 22).take 2 ++
      [.memrefCopy 34 35] ++
      (afterKernel.body.drop 25).take 5 ++
      [.bufMaterialize 39 40, .ret] := rfl
  unfold denoteCore
  rw [hsplit]
  dsimp only [afterKernel, LinalgVerify.Generated.FlagOSAbs.afterKernel, List.drop, List.take]
  repeat rw [denoteStmts_append]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [evalScalarBin_muli, hmul, evalScalarBin_addi, after_tile_len_eq (4 * px) N, after_tile_offset_zero (4 * px), hsz]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_zero _ 34 35 (Int.ofNat (4 * px)) rfl rfl rfl hgm2 rfl)]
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

private theorem after_core_denote_eq (N gx : Nat) (xs : List FVal)
    (hxs : xs.length = N) (c : CoreId) (hc : c.py = 0 ∧ c.pz = 0) :
    denoteCore afterKernel c.px (bindCorePid (afterBaseEnv N gx) 9 10 11 c)
      (mkAbsStore (xs.map ElemVal.f32) N) =
    .ok (absCoreEffectSpec N xs c) := by
  rcases c with ⟨px, py, pz⟩
  rcases hc with ⟨rfl, rfl⟩
  let sz := tile4Len (4 * px) N
  have hle4 : sz ≤ 4 := tile4Len_le4 (4 * px) N
  by_cases hsz0 : sz = 0
  · have h := after_core_denote_sz0 N gx px (mkAbsStore (xs.map ElemVal.f32) N) rfl rfl hsz0
    simpa [absCoreEffectSpec, sz, hsz0, recordViewWrites, recordViewWritesAux, MemRefView.addrs1D, MemRefView.addrs1DAux] using h
  have hbounds : 4 * px + sz ≤ N := tile4Len_pos_bounds (by omega)
  have hmul : (Int.ofNat px) * 4 = Int.ofNat (4 * px) := by simp [Int.mul_comm]
  let gm0 := mkAbsStore (xs.map ElemVal.f32) N
  have hgm2 : gm0.find? 2 = some (xs.map ElemVal.f32) := rfl
  have hgm3 : gm0.find? 3 = some (List.replicate N (.f32 FVal.zero)) := rfl
  let xTile := (xs.drop (4 * px)).take sz
  have hxlen : xTile.length = sz := by simp [xTile, List.length_take, List.length_drop]; omega
  have hxtpad : (padTile4 (xTile.map ElemVal.f32)).length = 4 := padTile4_length (by simp [hxlen]; exact hle4)
  have hsplit : afterKernel.body =
      afterKernel.body.take 22 ++
      (afterKernel.body.drop 22).take 2 ++
      [.memrefCopy 34 35] ++
      (afterKernel.body.drop 25).take 5 ++
      [.bufMaterialize 39 40, .ret] := rfl
  dsimp only [absCoreEffectSpec]
  unfold denoteCore
  rw [hsplit]
  dsimp only [afterKernel, LinalgVerify.Generated.FlagOSAbs.afterKernel, List.drop, List.take]
  repeat rw [denoteStmts_append]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [evalScalarBin_muli, hmul, evalScalarBin_addi, after_tile_len_eq (4 * px) N, after_tile_offset_zero (4 * px)]
  simp only [show tile4Len (4 * px) N = sz from rfl]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [denoteStmts_singleton_false _ _ _ rfl
      (denoteStmt_memrefCopy_gm_to_ub4_pad _ 34 35 (4 * px) sz rfl rfl rfl hgm2 rfl (by omega) hle4)]
  dsimp only
  have hub_upd :
      BufferStore.update [(1000, List.replicate 4 ElemVal.undef)] 1000 (padTile4 (xTile.map ElemVal.f32)) =
      [(1000, padTile4 (xTile.map ElemVal.f32))] := rfl
  rw [hub_upd]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 36 20 rfl rfl hxtpad)]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorAbsF_pad4 _ 37 36 rfl (by omega))]
  rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_cons_false _ _ _ _ rfl
      (denoteStmt_tensorExtractSlice_pad4 _ 39 37 (.var 30) (.var 33) sz rfl rfl rfl (by simp [hxlen]) hle4)]
  rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  have hmap : (xTile.map FVal.abs).map ElemVal.f32 = xTile.map (fun x => ElemVal.f32 (FVal.abs x)) := by
    simp [List.map_map, Function.comp]
  rw [← hmap]
  simp only [List.nil_append]
  apply match_denoteStmts_materialize_ret px _ 39 40 (4 * px) sz ((xTile.map FVal.abs).map ElemVal.f32)
  · rfl
  · rfl
  · rfl
  · exact hgm3
  · simp [hxlen]
  · simp only [List.length_replicate]; exact hbounds
  · exact checkNoUndef_map_f32 _ _ _
  · rfl

theorem parametric_grid_denote_equiv (N gx : Nat) (xs : List FVal) (hxs : xs.length = N) :
    denoteGridOutput (beforeKernelOfLen N) { gx := gx, gy := 1, gz := 1 }
      (bindCorePid (beforeBaseEnv N) 8 9 10)
      (mkAbsStore (xs.map ElemVal.f32) N) 3
    = denoteGridOutput afterKernel { gx := gx, gy := 1, gz := 1 }
      (bindCorePid (afterBaseEnv N gx) 9 10 11)
      (mkAbsStore (xs.map ElemVal.f32) N) 3 := by
  let gm0 := mkAbsStore (xs.map ElemVal.f32) N
  let grid : GridDim := { gx := gx, gy := 1, gz := 1 }
  have hc_grid : ∀ c ∈ grid.allCores, c.py = 0 ∧ c.pz = 0 := by
    intro c hc
    rw [GridDim.allCores_1d, List.mem_map] at hc
    rcases hc with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl⟩
  have hB : ∀ c ∈ grid.allCores,
      denoteCore (beforeKernelOfLen N) (grid.linearId c) (bindCorePid (beforeBaseEnv N) 8 9 10 c) gm0 =
      .ok (absCoreEffectSpec N xs c) := by
    intro c hc
    rcases hc_grid c hc with ⟨hpy, hpz⟩
    have hlin : grid.linearId c = c.px := by simp [GridDim.linearId, grid, hpy, hpz]
    rw [hlin]
    exact before_core_denote_eq N xs hxs c ⟨hpy, hpz⟩
  have hA : ∀ c ∈ grid.allCores,
      denoteCore afterKernel (grid.linearId c) (bindCorePid (afterBaseEnv N gx) 9 10 11 c) gm0 =
      .ok (absCoreEffectSpec N xs c) := by
    intro c hc
    rcases hc_grid c hc with ⟨hpy, hpz⟩
    have hlin : grid.linearId c = c.px := by simp [GridDim.linearId, grid, hpy, hpz]
    rw [hlin]
    exact after_core_denote_eq N gx xs hxs c ⟨hpy, hpz⟩
  have hpart : ∀ c ∈ grid.allCores,
      (∀ a ∈ (absCoreEffectSpec N xs c).reads, a.1 ≠ 3) ∧
      (∀ a ∈ (absCoreEffectSpec N xs c).writeAddrs, a.1 = 3 ∧ a.2 / 4 = c.px) := by
    intro c _
    refine ⟨?_, ?_⟩
    · intro a ha
      have hb := addrs1D_mem_bufId rfl ⟨4 * c.px, rfl⟩ ha
      dsimp only at hb; rw [hb]; decide
    · apply writeAddrs_mem_of_writes
      intro w hw
      have hw' := recordViewWrites_mem_addr (off := 4 * c.px) rfl rfl hw
      rcases hw' with hnil | ⟨hb, hlo, hhi⟩
      · cases hnil
      · have hsz4 : tile4Len (4 * c.px) N ≤ 4 := tile4Len_le4 _ _
        simp only [MemRefView.size1D] at hhi
        exact ⟨hb, by omega⟩
  have hsep : separated (grid.allCores.map (absCoreEffectSpec N xs)) = true :=
    separated_1d_of_key_partition gx (absCoreEffectSpec N xs) 3 (fun a => a.2 / 4) hpart
  exact denoteGridOutput_eq_of_core_writes_eq (beforeKernelOfLen N) afterKernel grid
    (bindCorePid (beforeBaseEnv N) 8 9 10) (bindCorePid (afterBaseEnv N gx) 9 10 11)
    gm0 3 (absCoreEffectSpec N xs) (absCoreEffectSpec N xs)
    hB hA hsep hsep (fun _ _ => rfl)

end LinalgVerify.Proofs.FlagOSAbs
