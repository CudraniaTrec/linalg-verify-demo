/-
  Machine-checked Lean 4 proof for `flagos_flaggems_sub` (Huawei Ascend MLIR Linalg IR).
  Proves Deep -> Shallow equivalence and parametric `(N, gx)` full-grid equivalence
  directly on `Generated.FlagOSSub.{beforeKernel,afterKernel}` via `denoteGridOutput`.
-/

import LinalgVerify.Generated.FlagOSSub
import LinalgVerify.DenoteLemmas

namespace LinalgVerify.Proofs.FlagOSSub

open LinalgVerify

abbrev beforeKernel : KernelFunc := LinalgVerify.Generated.FlagOSSub.beforeKernel
abbrev afterKernel : KernelFunc := LinalgVerify.Generated.FlagOSSub.afterKernel

def beforeBaseEnv (cap : Nat) : Env := [
  (0, .view { bufId := 0, offset := 0, sizes := [4], strides := [1] }),
  (1, .view { bufId := 1, offset := 0, sizes := [4], strides := [1] }),
  (2, .view { bufId := 2, offset := 0, sizes := [cap], strides := [1] }),
  (3, .view { bufId := 3, offset := 0, sizes := [cap], strides := [1] }),
  (4, .view { bufId := 4, offset := 0, sizes := [cap], strides := [1] }),
  (5, .scalar (.i32 (Int.ofNat cap))),
  (6, .scalar (.i32 1)),
  (7, .scalar (.i32 1)),
  (8, .scalar (.i32 1)),
  (9, .scalar (.i32 0)),
  (10, .scalar (.i32 0)),
  (11, .scalar (.i32 0))
]

def afterBaseEnv (cap gx : Nat) : Env := [
  (0, .view { bufId := 0, offset := 0, sizes := [4], strides := [1] }),
  (1, .view { bufId := 1, offset := 0, sizes := [4], strides := [1] }),
  (2, .view { bufId := 2, offset := 0, sizes := [cap], strides := [1] }),
  (3, .view { bufId := 3, offset := 0, sizes := [cap], strides := [1] }),
  (4, .scalar (.i32 1)),
  (5, .view { bufId := 4, offset := 0, sizes := [cap], strides := [1] }),
  (6, .scalar (.i32 (Int.ofNat cap))),
  (7, .scalar (.i32 (Int.ofNat cap))),
  (8, .scalar (.i32 1)),
  (9, .scalar (.i32 1)),
  (10, .scalar (.i32 (Int.ofNat gx))),
  (11, .scalar (.i32 0)),
  (12, .scalar (.i32 0)),
  (13, .scalar (.i32 0))
]

def mkSubStore (xs ys : List ElemVal) (outLen : Nat) : BufferStore := [
  (0, List.replicate 4 (.i32 0)),
  (1, List.replicate 4 (.i32 0)),
  (2, xs),
  (3, ys),
  (4, List.replicate outLen (.f32 FVal.zero))
]

def subBeforeOut (x0 x1 x2 y0 y1 y2 : FVal) : List ElemVal :=
  [.f32 (FVal.sub x0 y0), .f32 (FVal.sub x1 y1), .f32 (FVal.sub x2 y2)]

def subAfterOut (x0 x1 x2 y0 y1 y2 : FVal) : List ElemVal :=
  [.f32 (FVal.sub x0 (FVal.mul y0 FVal.one)),
   .f32 (FVal.sub x1 (FVal.mul y1 FVal.one)),
   .f32 (FVal.sub x2 (FVal.mul y2 FVal.one))]

theorem universal_symbolic_equiv (x0 x1 x2 y0 y1 y2 : FVal) :
    subBeforeOut x0 x1 x2 y0 y1 y2 = subAfterOut x0 x1 x2 y0 y1 y2 := by
  simp [subBeforeOut, subAfterOut, FVal.mul_one]

theorem denote_before_eq_shallow (x0 x1 x2 y0 y1 y2 : FVal) :
    denoteGridOutput beforeKernel { gx := 1, gy := 1, gz := 1 }
      (bindCorePid (beforeBaseEnv 3) 9 10 11)
      (mkSubStore [.f32 x0, .f32 x1, .f32 x2] [.f32 y0, .f32 y1, .f32 y2] 3) 4
    = .ok (subBeforeOut x0 x1 x2 y0 y1 y2) := by
  rfl

theorem denote_after_eq_shallow (x0 x1 x2 y0 y1 y2 : FVal) :
    denoteGridOutput afterKernel { gx := 1, gy := 1, gz := 1 }
      (bindCorePid (afterBaseEnv 3 1) 11 12 13)
      (mkSubStore [.f32 x0, .f32 x1, .f32 x2] [.f32 y0, .f32 y1, .f32 y2] 3) 4
    = .ok (subAfterOut x0 x1 x2 y0 y1 y2) := by
  rfl

theorem universal_denote_equiv (x0 x1 x2 y0 y1 y2 : FVal) :
    denoteGridOutput beforeKernel { gx := 1, gy := 1, gz := 1 }
      (bindCorePid (beforeBaseEnv 3) 9 10 11)
      (mkSubStore [.f32 x0, .f32 x1, .f32 x2] [.f32 y0, .f32 y1, .f32 y2] 3) 4
    = denoteGridOutput afterKernel { gx := 1, gy := 1, gz := 1 }
      (bindCorePid (afterBaseEnv 3 1) 11 12 13)
      (mkSubStore [.f32 x0, .f32 x1, .f32 x2] [.f32 y0, .f32 y1, .f32 y2] 3) 4 := by
  rw [denote_before_eq_shallow, denote_after_eq_shallow, universal_symbolic_equiv]

def beforeKernelOfLen (N : Nat) : KernelFunc :=
  { beforeKernel with body := .constInt 12 (Int.ofNat N) true :: beforeKernel.body.tail! }

def beforeCoreEffectSpec (N : Nat) (xs ys : List FVal) (c : CoreId) : CoreEffect :=
  let base := 4 * c.px
  let sz := tile4Len base N
  let xTile := (xs.drop base).take sz
  let yTile := (ys.drop base).take sz
  let outVals := List.zipWith (fun x y => ElemVal.f32 (FVal.sub x y)) xTile yTile
  let vIn0 : MemRefView := { bufId := 2, offset := Int.ofNat base, sizes := [sz], strides := [1] }
  let vIn1 : MemRefView := { bufId := 3, offset := Int.ofNat base, sizes := [sz], strides := [1] }
  let vOut : MemRefView := { bufId := 4, offset := Int.ofNat base, sizes := [sz], strides := [1] }
  { coreIdx := c.px
  , reads := vIn0.addrs1D ++ vIn1.addrs1D
  , writes := recordViewWrites vOut outVals [] }

def afterCoreEffectSpec (N : Nat) (xs ys : List FVal) (c : CoreId) : CoreEffect :=
  let base := 4 * c.px
  let sz := tile4Len base N
  let xTile := (xs.drop base).take sz
  let yTile := (ys.drop base).take sz
  let outVals := List.zipWith (fun x y => ElemVal.f32 (FVal.sub x (FVal.mul y FVal.one))) xTile yTile
  let vIn0 : MemRefView := { bufId := 2, offset := Int.ofNat base, sizes := [sz], strides := [1] }
  let vIn1 : MemRefView := { bufId := 3, offset := Int.ofNat base, sizes := [sz], strides := [1] }
  let vOut : MemRefView := { bufId := 4, offset := Int.ofNat base, sizes := [sz], strides := [1] }
  { coreIdx := c.px
  , reads := vIn0.addrs1D ++ vIn1.addrs1D
  , writes := recordViewWrites vOut outVals [] }

private theorem before_core_denote_sz0 (N px : Nat) (gm0 : BufferStore)
    {xs ys outBuf : List ElemVal}
    (hgm2 : gm0.find? 2 = some xs) (hgm3 : gm0.find? 3 = some ys) (hgm4 : gm0.find? 4 = some outBuf)
    (hsz : tile4Len (4 * px) N = 0) :
    denoteCore (beforeKernelOfLen N) px (bindCorePid (beforeBaseEnv N) 9 10 11 ⟨px, 0, 0⟩) gm0 =
    .ok { coreIdx := px, reads := [], writes := [] } := by
  have hmul : (Int.ofNat px) * 4 = Int.ofNat (4 * px) := by simp [Int.mul_comm]
  have hsplit : (beforeKernelOfLen N).body =
      (beforeKernelOfLen N).body.take 11 ++
      ((beforeKernelOfLen N).body.drop 11).take 2 ++
      [.memrefCopy 23 24] ++
      ((beforeKernelOfLen N).body.drop 14).take 5 ++
      [.memrefCopy 28 29] ++
      ((beforeKernelOfLen N).body.drop 20).take 5 ++
      [.bufMaterialize 33 34, .ret] := rfl
  unfold denoteCore
  rw [hsplit]
  dsimp only [beforeKernelOfLen, beforeKernel, LinalgVerify.Generated.FlagOSSub.beforeKernel, List.tail!, List.drop, List.take]
  repeat rw [denoteStmts_append]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [evalScalarBin_muli, hmul, evalScalarBin_addi, before_tile_len_eq (4 * px) N, hsz]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_zero _ 23 24 (Int.ofNat (4 * px)) rfl rfl rfl hgm2 rfl)]
  dsimp only
  have hub1000 : BufferStore.update [(1000, List.replicate 4 ElemVal.undef)] 1000 (List.replicate 4 ElemVal.undef) =
      [(1000, List.replicate 4 ElemVal.undef)] := rfl
  rw [hub1000]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_zero _ 28 29 (Int.ofNat (4 * px)) rfl rfl rfl hgm3 rfl)]
  dsimp only
  have hub1001 : BufferStore.update [(1001, List.replicate 4 ElemVal.undef), (1000, List.replicate 4 ElemVal.undef)]
      1001 (List.replicate 4 ElemVal.undef) =
      [(1001, List.replicate 4 ElemVal.undef), (1000, List.replicate 4 ElemVal.undef)] := rfl
  rw [hub1001]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  apply match_denoteStmts_materialize_ret_zero px _ 33 34 (Int.ofNat (4 * px))
  · rfl
  · rfl
  · rfl
  · exact hgm4
  · rfl

private theorem before_core_denote_eq (N : Nat) (xs ys : List FVal)
    (hxs : xs.length = N) (hys : ys.length = N) (c : CoreId) (hc : c.py = 0 ∧ c.pz = 0) :
    denoteCore (beforeKernelOfLen N) c.px (bindCorePid (beforeBaseEnv N) 9 10 11 c)
      (mkSubStore (xs.map ElemVal.f32) (ys.map ElemVal.f32) N) =
    .ok (beforeCoreEffectSpec N xs ys c) := by
  rcases c with ⟨px, py, pz⟩
  rcases hc with ⟨rfl, rfl⟩
  let sz := tile4Len (4 * px) N
  have hle4 : sz ≤ 4 := tile4Len_le4 (4 * px) N
  by_cases hsz0 : sz = 0
  · have h := before_core_denote_sz0 N px (mkSubStore (xs.map ElemVal.f32) (ys.map ElemVal.f32) N) rfl rfl rfl hsz0
    simpa [beforeCoreEffectSpec, sz, hsz0, recordViewWrites, recordViewWritesAux, MemRefView.addrs1D, MemRefView.addrs1DAux] using h
  have hbounds : 4 * px + sz ≤ N := tile4Len_pos_bounds (by omega)
  have hmul : (Int.ofNat px) * 4 = Int.ofNat (4 * px) := by simp [Int.mul_comm]
  let gm0 := mkSubStore (xs.map ElemVal.f32) (ys.map ElemVal.f32) N
  have hgm2 : gm0.find? 2 = some (xs.map ElemVal.f32) := rfl
  have hgm3 : gm0.find? 3 = some (ys.map ElemVal.f32) := rfl
  have hgm4 : gm0.find? 4 = some (List.replicate N (.f32 FVal.zero)) := rfl
  let xTile := (xs.drop (4 * px)).take sz
  let yTile := (ys.drop (4 * px)).take sz
  have hxlen : xTile.length = sz := by simp [xTile, List.length_take, List.length_drop]; omega
  have hylen : yTile.length = sz := by simp [yTile, List.length_take, List.length_drop]; omega
  have hxtpad : (padTile4 (xTile.map ElemVal.f32)).length = 4 := padTile4_length (by simp [hxlen]; exact hle4)
  have hytpad : (padTile4 (yTile.map ElemVal.f32)).length = 4 := padTile4_length (by simp [hylen]; exact hle4)
  have hsplit : (beforeKernelOfLen N).body =
      (beforeKernelOfLen N).body.take 11 ++
      ((beforeKernelOfLen N).body.drop 11).take 2 ++
      [.memrefCopy 23 24] ++
      ((beforeKernelOfLen N).body.drop 14).take 5 ++
      [.memrefCopy 28 29] ++
      ((beforeKernelOfLen N).body.drop 20).take 5 ++
      [.bufMaterialize 33 34, .ret] := rfl
  dsimp only [beforeCoreEffectSpec]
  unfold denoteCore
  rw [hsplit]
  dsimp only [beforeKernelOfLen, beforeKernel, LinalgVerify.Generated.FlagOSSub.beforeKernel, List.tail!, List.drop, List.take]
  repeat rw [denoteStmts_append]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [evalScalarBin_muli, hmul, evalScalarBin_addi, before_tile_len_eq (4 * px) N]
  simp only [show tile4Len (4 * px) N = sz from rfl]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [denoteStmts_singleton_false _ _ _ rfl
      (denoteStmt_memrefCopy_gm_to_ub4_pad _ 23 24 (4 * px) sz rfl rfl rfl hgm2 rfl (by omega) hle4)]
  dsimp only
  have hub1_upd :
      BufferStore.update [(1000, List.replicate 4 ElemVal.undef)] 1000 (padTile4 (xTile.map ElemVal.f32)) =
      [(1000, padTile4 (xTile.map ElemVal.f32))] := rfl
  rw [hub1_upd]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 25 18 rfl rfl hxtpad)]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [denoteStmts_singleton_false _ _ _ rfl
      (denoteStmt_memrefCopy_gm_to_ub4_pad _ 28 29 (4 * px) sz rfl rfl rfl hgm3 rfl (by omega) hle4)]
  dsimp only
  have hub2_upd :
      BufferStore.update [(1001, List.replicate 4 ElemVal.undef), (1000, padTile4 (xTile.map ElemVal.f32))] 1001
        (padTile4 (yTile.map ElemVal.f32)) =
      [(1001, padTile4 (yTile.map ElemVal.f32)), (1000, padTile4 (xTile.map ElemVal.f32))] := rfl
  rw [hub2_upd]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 30 27 rfl rfl hytpad)]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorBin_pad4 _ 31 .subf 25 30 rfl rfl (by omega) (by omega))]
  rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_cons_false _ _ _ _ rfl
      (denoteStmt_tensorExtractSlice_pad4 _ 33 31 (.lit 0) (.var 22) sz rfl rfl rfl (by simp [hxlen, hylen]) hle4)]
  rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  simp only [List.nil_append]
  have hzw : (List.zipWith FVal.sub ((xs.drop (4 * px)).take sz) ((ys.drop (4 * px)).take sz)).map ElemVal.f32 =
      List.zipWith (fun x y => ElemVal.f32 (FVal.sub x y)) ((xs.drop (4 * px)).take sz) ((ys.drop (4 * px)).take sz) := by
    have h : ∀ a b : List FVal, (List.zipWith FVal.sub a b).map ElemVal.f32 = List.zipWith (fun x y => ElemVal.f32 (FVal.sub x y)) a b := by
      intro a b; induction a generalizing b with | nil => cases b <;> rfl | cons _ _ ih => cases b with | nil => rfl | cons _ _ => exact congrArg (_ :: ·) (ih _)
    exact h _ _
  rw [← hzw]
  apply match_denoteStmts_materialize_ret px _ 33 34 (4 * px) sz ((List.zipWith FVal.sub xTile yTile).map ElemVal.f32)
  · rfl
  · rfl
  · rfl
  · exact hgm4
  · simp [hxlen, hylen]
  · simp only [List.length_replicate]; exact hbounds
  · exact checkNoUndef_map_f32 _ _ _
  · rfl

private theorem after_core_denote_sz0 (N gx px : Nat) (gm0 : BufferStore)
    {xs ys outBuf : List ElemVal}
    (hgm2 : gm0.find? 2 = some xs) (hgm3 : gm0.find? 3 = some ys) (hgm4 : gm0.find? 4 = some outBuf)
    (hsz : tile4Len (4 * px) N = 0) :
    denoteCore afterKernel px (bindCorePid (afterBaseEnv N gx) 11 12 13 ⟨px, 0, 0⟩) gm0 =
    .ok { coreIdx := px, reads := [], writes := [] } := by
  have hmul : (Int.ofNat px) * 4 = Int.ofNat (4 * px) := by simp [Int.mul_comm]
  have hsplit : afterKernel.body =
      afterKernel.body.take 22 ++
      (afterKernel.body.drop 22).take 2 ++
      [.memrefCopy 36 37] ++
      (afterKernel.body.drop 25).take 5 ++
      [.memrefCopy 41 42] ++
      (afterKernel.body.drop 31).take 9 ++
      [.bufMaterialize 50 51, .ret] := rfl
  unfold denoteCore
  rw [hsplit]
  dsimp only [afterKernel, LinalgVerify.Generated.FlagOSSub.afterKernel, List.drop, List.take]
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
  rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_zero _ 41 42 (Int.ofNat (4 * px)) rfl rfl rfl hgm3 rfl)]
  dsimp only
  have hub1001 : BufferStore.update [(1001, List.replicate 4 ElemVal.undef), (1000, List.replicate 4 ElemVal.undef)]
      1001 (List.replicate 4 ElemVal.undef) =
      [(1001, List.replicate 4 ElemVal.undef), (1000, List.replicate 4 ElemVal.undef)] := rfl
  rw [hub1001]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  apply match_denoteStmts_materialize_ret_zero px _ 50 51 (Int.ofNat (4 * px))
  · rfl
  · rfl
  · rfl
  · exact hgm4
  · rfl

private theorem after_core_denote_eq (N gx : Nat) (xs ys : List FVal)
    (hxs : xs.length = N) (hys : ys.length = N) (c : CoreId) (hc : c.py = 0 ∧ c.pz = 0) :
    denoteCore afterKernel c.px (bindCorePid (afterBaseEnv N gx) 11 12 13 c)
      (mkSubStore (xs.map ElemVal.f32) (ys.map ElemVal.f32) N) =
    .ok (afterCoreEffectSpec N xs ys c) := by
  rcases c with ⟨px, py, pz⟩
  rcases hc with ⟨rfl, rfl⟩
  let sz := tile4Len (4 * px) N
  have hle4 : sz ≤ 4 := tile4Len_le4 (4 * px) N
  by_cases hsz0 : sz = 0
  · have h := after_core_denote_sz0 N gx px (mkSubStore (xs.map ElemVal.f32) (ys.map ElemVal.f32) N) rfl rfl rfl hsz0
    simpa [afterCoreEffectSpec, sz, hsz0, recordViewWrites, recordViewWritesAux, MemRefView.addrs1D, MemRefView.addrs1DAux] using h
  have hbounds : 4 * px + sz ≤ N := tile4Len_pos_bounds (by omega)
  have hmul : (Int.ofNat px) * 4 = Int.ofNat (4 * px) := by simp [Int.mul_comm]
  let gm0 := mkSubStore (xs.map ElemVal.f32) (ys.map ElemVal.f32) N
  have hgm2 : gm0.find? 2 = some (xs.map ElemVal.f32) := rfl
  have hgm3 : gm0.find? 3 = some (ys.map ElemVal.f32) := rfl
  have hgm4 : gm0.find? 4 = some (List.replicate N (.f32 FVal.zero)) := rfl
  let xTile := (xs.drop (4 * px)).take sz
  let yTile := (ys.drop (4 * px)).take sz
  have hxlen : xTile.length = sz := by simp [xTile, List.length_take, List.length_drop]; omega
  have hylen : yTile.length = sz := by simp [yTile, List.length_take, List.length_drop]; omega
  have hxtpad : (padTile4 (xTile.map ElemVal.f32)).length = 4 := padTile4_length (by simp [hxlen]; exact hle4)
  have hytpad : (padTile4 (yTile.map ElemVal.f32)).length = 4 := padTile4_length (by simp [hylen]; exact hle4)
  have hsplit : afterKernel.body =
      afterKernel.body.take 22 ++
      (afterKernel.body.drop 22).take 2 ++
      [.memrefCopy 36 37] ++
      (afterKernel.body.drop 25).take 5 ++
      [.memrefCopy 41 42] ++
      (afterKernel.body.drop 31).take 9 ++
      [.bufMaterialize 50 51, .ret] := rfl
  dsimp only [afterCoreEffectSpec]
  unfold denoteCore
  rw [hsplit]
  dsimp only [afterKernel, LinalgVerify.Generated.FlagOSSub.afterKernel, List.drop, List.take]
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
  have hub1_upd :
      BufferStore.update [(1000, List.replicate 4 ElemVal.undef)] 1000 (padTile4 (xTile.map ElemVal.f32)) =
      [(1000, padTile4 (xTile.map ElemVal.f32))] := rfl
  rw [hub1_upd]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 38 22 rfl rfl hxtpad)]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  rw [denoteStmts_singleton_false _ _ _ rfl
      (denoteStmt_memrefCopy_gm_to_ub4_pad _ 41 42 (4 * px) sz rfl rfl rfl hgm3 rfl (by omega) hle4)]
  dsimp only
  have hub2_upd :
      BufferStore.update [(1001, List.replicate 4 ElemVal.undef), (1000, padTile4 (xTile.map ElemVal.f32))] 1001
        (padTile4 (yTile.map ElemVal.f32)) =
      [(1001, padTile4 (yTile.map ElemVal.f32)), (1000, padTile4 (xTile.map ElemVal.f32))] := rfl
  rw [hub2_upd]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 43 40 rfl rfl hytpad)]
  repeat rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorBin_pad4_fillRight _ 47 .mulf 43 46 rfl rfl (by omega))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorBin_pad4 _ 48 .subf 38 47 rfl rfl (by simp [hxlen, hylen]) (by omega))]
  rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_cons_false _ _ _ _ rfl
      (denoteStmt_tensorExtractSlice_pad4 _ 50 48 (.var 32) (.var 35) sz rfl rfl rfl (by simp [hxlen, hylen]) hle4)]
  rw [denoteStmts_cons_false _ _ _ _ rfl rfl]
  rw [denoteStmts_nil]; dsimp only
  have hzw_eq : ∀ a b : List FVal,
      ((List.zipWith (evalTensorBin .subf) a (b.map (fun y => evalTensorBin .mulf y FVal.one))).map ElemVal.f32) =
      List.zipWith (fun x y => ElemVal.f32 (FVal.sub x (FVal.mul y FVal.one))) a b := by
    intro a b
    induction a generalizing b with
    | nil => cases b <;> rfl
    | cons _ _ ih =>
        cases b with
        | nil => rfl
        | cons _ _ => exact congrArg (_ :: ·) (ih _)
  rw [← hzw_eq ((xs.drop (4 * px)).take sz) ((ys.drop (4 * px)).take sz)]
  simp only [List.nil_append]
  apply match_denoteStmts_materialize_ret px _ 50 51 (4 * px) sz
    ((List.zipWith (evalTensorBin .subf) xTile (yTile.map (fun y => evalTensorBin .mulf y FVal.one))).map ElemVal.f32)
  · rfl
  · rfl
  · rfl
  · exact hgm4
  · simp [hxlen, hylen]
  · simp only [List.length_replicate]; exact hbounds
  · exact checkNoUndef_map_f32 _ _ _
  · rfl

theorem parametric_grid_denote_equiv (N gx : Nat) (xs ys : List FVal)
    (hxs : xs.length = N) (hys : ys.length = N) :
    denoteGridOutput (beforeKernelOfLen N) { gx := gx, gy := 1, gz := 1 }
      (bindCorePid (beforeBaseEnv N) 9 10 11)
      (mkSubStore (xs.map ElemVal.f32) (ys.map ElemVal.f32) N) 4
    = denoteGridOutput afterKernel { gx := gx, gy := 1, gz := 1 }
      (bindCorePid (afterBaseEnv N gx) 11 12 13)
      (mkSubStore (xs.map ElemVal.f32) (ys.map ElemVal.f32) N) 4 := by
  let gm0 := mkSubStore (xs.map ElemVal.f32) (ys.map ElemVal.f32) N
  let grid : GridDim := { gx := gx, gy := 1, gz := 1 }
  have hc_grid : ∀ c ∈ grid.allCores, c.py = 0 ∧ c.pz = 0 := by
    intro c hc
    rw [GridDim.allCores_1d, List.mem_map] at hc
    rcases hc with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl⟩
  have hB : ∀ c ∈ grid.allCores,
      denoteCore (beforeKernelOfLen N) (grid.linearId c) (bindCorePid (beforeBaseEnv N) 9 10 11 c) gm0 =
      .ok (beforeCoreEffectSpec N xs ys c) := by
    intro c hc
    rcases hc_grid c hc with ⟨hpy, hpz⟩
    have hlin : grid.linearId c = c.px := by simp [GridDim.linearId, grid, hpy, hpz]
    rw [hlin]
    exact before_core_denote_eq N xs ys hxs hys c ⟨hpy, hpz⟩
  have hA : ∀ c ∈ grid.allCores,
      denoteCore afterKernel (grid.linearId c) (bindCorePid (afterBaseEnv N gx) 11 12 13 c) gm0 =
      .ok (afterCoreEffectSpec N xs ys c) := by
    intro c hc
    rcases hc_grid c hc with ⟨hpy, hpz⟩
    have hlin : grid.linearId c = c.px := by simp [GridDim.linearId, grid, hpy, hpz]
    rw [hlin]
    exact after_core_denote_eq N gx xs ys hxs hys c ⟨hpy, hpz⟩
  have hpartB : ∀ c ∈ grid.allCores,
      (∀ a ∈ (beforeCoreEffectSpec N xs ys c).reads, a.1 ≠ 4) ∧
      (∀ a ∈ (beforeCoreEffectSpec N xs ys c).writeAddrs, a.1 = 4 ∧ a.2 / 4 = c.px) := by
    intro c _
    refine ⟨?_, ?_⟩
    · intro a ha
      simp only [beforeCoreEffectSpec, List.mem_append] at ha
      rcases ha with ha | ha
      · have hb := addrs1D_mem_bufId rfl ⟨4 * c.px, rfl⟩ ha; dsimp only at hb; rw [hb]; decide
      · have hb := addrs1D_mem_bufId rfl ⟨4 * c.px, rfl⟩ ha; dsimp only at hb; rw [hb]; decide
    · apply writeAddrs_mem_of_writes
      intro w hw
      have hw' := recordViewWrites_mem_addr (off := 4 * c.px) rfl rfl hw
      rcases hw' with hnil | ⟨hb, hlo, hhi⟩
      · cases hnil
      · have hsz4 : tile4Len (4 * c.px) N ≤ 4 := tile4Len_le4 _ _
        simp only [MemRefView.size1D] at hhi
        exact ⟨hb, by omega⟩
  have hpartA : ∀ c ∈ grid.allCores,
      (∀ a ∈ (afterCoreEffectSpec N xs ys c).reads, a.1 ≠ 4) ∧
      (∀ a ∈ (afterCoreEffectSpec N xs ys c).writeAddrs, a.1 = 4 ∧ a.2 / 4 = c.px) := by
    intro c _
    refine ⟨?_, ?_⟩
    · intro a ha
      simp only [afterCoreEffectSpec, List.mem_append] at ha
      rcases ha with ha | ha
      · have hb := addrs1D_mem_bufId rfl ⟨4 * c.px, rfl⟩ ha; dsimp only at hb; rw [hb]; decide
      · have hb := addrs1D_mem_bufId rfl ⟨4 * c.px, rfl⟩ ha; dsimp only at hb; rw [hb]; decide
    · apply writeAddrs_mem_of_writes
      intro w hw
      have hw' := recordViewWrites_mem_addr (off := 4 * c.px) rfl rfl hw
      rcases hw' with hnil | ⟨hb, hlo, hhi⟩
      · cases hnil
      · have hsz4 : tile4Len (4 * c.px) N ≤ 4 := tile4Len_le4 _ _
        simp only [MemRefView.size1D] at hhi
        exact ⟨hb, by omega⟩
  have hsepB : separated (grid.allCores.map (beforeCoreEffectSpec N xs ys)) = true :=
    separated_1d_of_key_partition gx (beforeCoreEffectSpec N xs ys) 4 (fun a => a.2 / 4) hpartB
  have hsepA : separated (grid.allCores.map (afterCoreEffectSpec N xs ys)) = true :=
    separated_1d_of_key_partition gx (afterCoreEffectSpec N xs ys) 4 (fun a => a.2 / 4) hpartA
  have hw_eq : ∀ c ∈ grid.allCores, (beforeCoreEffectSpec N xs ys c).writes = (afterCoreEffectSpec N xs ys c).writes := by
    intro c _
    dsimp only [beforeCoreEffectSpec, afterCoreEffectSpec]
    have hmul1 : (fun x y => ElemVal.f32 (FVal.sub x y)) =
        (fun x y => ElemVal.f32 (FVal.sub x (FVal.mul y FVal.one))) := by
      funext x y; simp [FVal.mul_one]
    rw [hmul1]
  exact denoteGridOutput_eq_of_core_writes_eq (beforeKernelOfLen N) afterKernel grid
    (bindCorePid (beforeBaseEnv N) 9 10 11) (bindCorePid (afterBaseEnv N gx) 11 12 13)
    gm0 4 (beforeCoreEffectSpec N xs ys) (afterCoreEffectSpec N xs ys)
    hB hA hsepB hsepA hw_eq

end LinalgVerify.Proofs.FlagOSSub
