/-
  Machine-checked Lean 4 proof for `flagos_loop_tiled_add` (Huawei Ascend MLIR Linalg IR).
  Proves lockstep `scf.for` grid-strided loop invariant + equivalence via `runForTrips_rel`,
  partitioned disjoint writes across all cores (`separated_1d_of_mod_partition`), and
  full-grid `denoteGridOutput` equivalence for arbitrary parametric `(N, gx)` with `0 < gx`.
-/

import LinalgVerify.Generated.FlagOSLoopAdd
import LinalgVerify.DenoteLemmas

namespace LinalgVerify.Proofs.FlagOSLoopAdd

open LinalgVerify

local macro "env_find_hit" : tactic =>
  `(tactic| (
    try dsimp only [getInt, getIntOp]
    repeat (first
      | rw [Env.find?_set_self]
      | rw [Env.find?_set_ne _ _ (by decide)])
    try simp only [MemRefView.subview1D, MemRefView.stride1D, Int.add_zero, Int.mul_zero, Int.mul_one, List.headD]
    try rfl))

local macro "env_find_hyp " h:term : tactic =>
  `(tactic| (
    try dsimp only [getInt, getIntOp]
    repeat rw [Env.find?_set_ne _ _ (by decide)]
    first | exact $h | (have h__ := $h; rw [h__]; try rfl)))

abbrev beforeKernel : KernelFunc := LinalgVerify.Generated.FlagOSLoopAdd.beforeKernel
abbrev afterKernel : KernelFunc := LinalgVerify.Generated.FlagOSLoopAdd.afterKernel

def beforeBaseEnv (N gx : Nat) : Env := [
  (0, .view { bufId := 0, offset := 0, sizes := [4], strides := [1] }),
  (1, .view { bufId := 1, offset := 0, sizes := [4], strides := [1] }),
  (2, .view { bufId := 2, offset := 0, sizes := [N], strides := [1] }),
  (3, .view { bufId := 3, offset := 0, sizes := [N], strides := [1] }),
  (4, .view { bufId := 4, offset := 0, sizes := [N], strides := [1] }),
  (5, .scalar (.i32 (Int.ofNat N))),
  (6, .scalar (.i32 (Int.ofNat gx))),
  (7, .scalar (.i32 1)),
  (8, .scalar (.i32 1)),
  (9, .scalar (.i32 0)),
  (10, .scalar (.i32 0)),
  (11, .scalar (.i32 0))
]

def afterBaseEnv (N gx : Nat) : Env := [
  (0, .view { bufId := 0, offset := 0, sizes := [4], strides := [1] }),
  (1, .view { bufId := 1, offset := 0, sizes := [4], strides := [1] }),
  (2, .view { bufId := 2, offset := 0, sizes := [N], strides := [1] }),
  (3, .view { bufId := 3, offset := 0, sizes := [N], strides := [1] }),
  (4, .scalar (.i32 1)),
  (5, .view { bufId := 4, offset := 0, sizes := [N], strides := [1] }),
  (6, .scalar (.i32 (Int.ofNat N))),
  (7, .scalar (.i32 0)),
  (8, .scalar (.i32 (Int.ofNat gx))),
  (9, .scalar (.i32 1)),
  (10, .scalar (.i32 1)),
  (11, .scalar (.i32 0)),
  (12, .scalar (.i32 0)),
  (13, .scalar (.i32 0))
]

def mkLoopAddStore (xs ys : List ElemVal) (outLen : Nat) : BufferStore := [
  (0, List.replicate 4 (.i32 0)),
  (1, List.replicate 4 (.i32 0)),
  (2, xs),
  (3, ys),
  (4, List.replicate outLen (.f32 FVal.zero))
]

/-! ## Generic Abstract-Env Statement Step Helpers -/

private theorem denoteStmt_scalarBin_of (st : CoreState) (dst : VarId) (op : ScalarBinOp)
    (l r : VarId) {a b : Int}
    (hl : getInt st.env l = .ok a) (hr : getInt st.env r = .ok b) :
    denoteStmt st (.scalarBin dst op l r) =
      .ok (CoreState.mk (st.env.set dst (.scalar (.idx (evalScalarBin op a b))))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hl hr ⊢
  unfold denoteStmt
  dsimp only
  rw [hl, hr]

private theorem denoteStmt_memrefReinterpretCast_of (st : CoreState) (dst src : VarId)
    (offOp : IntOperand) (sz : Nat) (strideOp : IntOperand)
    {v : MemRefView} {o sv : Int}
    (hsrc : st.env.find? src = some (.view v))
    (ho : getIntOp st.env offOp = .ok o)
    (hs : getIntOp st.env strideOp = .ok sv) :
    denoteStmt st (.memrefReinterpretCast dst src offOp sz strideOp) =
      .ok (CoreState.mk (st.env.set dst (.view { bufId := v.bufId, offset := o, sizes := [sz], strides := [sv] }))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hsrc ho hs ⊢
  unfold denoteStmt
  dsimp only [getView]
  rw [hsrc, ho, hs]

private theorem denoteStmt_memrefAlloc_of (st : CoreState) (dst : VarId) (sz : Nat) (isF : Bool) :
    denoteStmt st (.memrefAlloc dst sz isF) =
      .ok (CoreState.mk (st.env.set dst (.view { bufId := 1000 + st.nextAllocId, offset := 0, sizes := [sz], strides := [1] }))
        st.gm ((1000 + st.nextAllocId, List.replicate sz ElemVal.undef) :: st.ub)
        (st.nextAllocId + 1) st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  rfl

private theorem denoteStmt_memrefSubview_of (st : CoreState) (dst src : VarId)
    (offOp szOp : IntOperand) (stride : Nat)
    {v : MemRefView} {o : Int} {sz : Nat}
    (hsrc : st.env.find? src = some (.view v))
    (ho : getIntOp st.env offOp = .ok o)
    (hsz : getIntOp st.env szOp = .ok (Int.ofNat sz)) :
    denoteStmt st (.memrefSubview dst src offOp szOp stride) =
      .ok (CoreState.mk (st.env.set dst (.view (v.subview1D o sz (Int.ofNat stride))))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hsrc ho hsz ⊢
  unfold denoteStmt
  dsimp only [getView]
  rw [hsrc, ho, hsz]
  dsimp only
  have hnn : ¬(Int.ofNat sz < 0) := by change ¬((sz : Int) < 0); omega
  have hto : (Int.ofNat sz).toNat = sz := rfl
  rw [if_neg hnn, hto]
  rfl

private theorem denoteStmt_tensorEmpty_of (st : CoreState) (dst : VarId) (sz : Nat) :
    denoteStmt st (.tensorEmpty dst sz) =
      .ok (CoreState.mk (st.env.set dst (.tensor { shape := [sz], data := List.replicate sz .undef }))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  rfl

private theorem find?_set_skip {env : Env} {k1 k2 : VarId} {v : SSAVal} {res : Option SSAVal}
    (hne : k1 ≠ k2) (h : env.find? k2 = res) :
    (env.set k1 v).find? k2 = res := by
  rw [Env.find?_set_ne _ _ hne, h]

private theorem bufferStore_update_cons_self (s : BufferStore) (b : BufId) (v1 v2 : List ElemVal) :
    BufferStore.update ((b, v1) :: s) b v2 = (b, v2) :: s := by
  simp [BufferStore.update]

private theorem bufferStore_find?_cons_self (s : BufferStore) (b : BufId) (v : List ElemVal) :
    BufferStore.find? ((b, v) :: s) b = some v := by
  simp [BufferStore.find?]

private theorem exists_of_denoteStmts_materialize_global (st : CoreState) (tVar vVar : VarId)
    {bid : BufId} {outBuf : List ElemVal} (off sz : Nat) (vals : List ElemVal)
    (P : CoreState → Prop)
    (hnh : st.halted = false)
    (ht : st.env.find? tVar = some (.tensor { shape := [sz], data := vals }))
    (hv : st.env.find? vVar = some (.view { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] }))
    (hub : st.ub.find? bid = none) (hgm : st.gm.find? bid = some outBuf)
    (hlen : vals.length = sz) (hle : off + sz ≤ outBuf.length)
    (hdef : MemRefView.checkNoUndef "bufferization.materialize_in_destination"
      { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } vals = .ok ())
    (hk : ∀ gm' outBuf', gm'.find? bid = some outBuf' → outBuf'.length = outBuf.length →
      (∀ b, b ≠ bid → gm'.find? b = st.gm.find? b) →
      P (CoreState.mk st.env gm' st.ub st.nextAllocId st.reads
        (recordViewWrites { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } vals st.writes)
        st.halted)) :
    ∃ st', denoteStmts st [.bufMaterialize tVar vVar] = .ok st' ∧ P st' := by
  rcases denoteStmt_bufMaterialize_global st tVar vVar off sz vals ht hv hub hgm hlen hle hdef with
    ⟨gm', outBuf', hmat, hgm', hlen', hother⟩
  refine ⟨_, ?_, hk gm' outBuf' hgm' hlen' hother⟩
  exact denoteStmts_singleton_false st _ _ hnh hmat

private theorem exists_of_denoteStmts_materialize_global_zero (st : CoreState) (tVar vVar : VarId)
    {bid : BufId} {outBuf : List ElemVal} (off : Int)
    (P : CoreState → Prop)
    (hnh : st.halted = false)
    (ht : st.env.find? tVar = some (.tensor { shape := [0], data := [] }))
    (hv : st.env.find? vVar = some (.view { bufId := bid, offset := off, sizes := [0], strides := [1] }))
    (hub : st.ub.find? bid = none) (hgm : st.gm.find? bid = some outBuf)
    (hk : ∀ gm' outBuf', gm'.find? bid = some outBuf' → outBuf'.length = outBuf.length →
      (∀ b, b ≠ bid → gm'.find? b = st.gm.find? b) →
      P (CoreState.mk st.env gm' st.ub st.nextAllocId st.reads st.writes st.halted)) :
    ∃ st', denoteStmts st [.bufMaterialize tVar vVar] = .ok st' ∧ P st' := by
  rcases denoteStmt_bufMaterialize_global_zero st tVar vVar off ht hv hub hgm with
    ⟨gm', outBuf', hmat, hgm', hlen', hother⟩
  refine ⟨_, ?_, hk gm' outBuf' hgm' hlen' hother⟩
  exact denoteStmts_singleton_false st _ _ hnh hmat

/-! ## Lockstep `scf.for` Loop Invariant & Equivalence Relation -/

private theorem denoteStmt_scfFor_noIter (st : CoreState) (iv : VarId) (lbOp ubOp stepOp : IntOperand)
    (body : List Stmt) {lb ubVal step : Int}
    (hlb : getIntOp st.env lbOp = .ok lb) (hub : getIntOp st.env ubOp = .ok ubVal) (hstep : getIntOp st.env stepOp = .ok step)
    (hpos : 0 < step) :
    denoteStmt st (.scfFor none iv lbOp ubOp stepOp none body none) =
      runForTrips (fun cur curIv =>
        let ⟨cEnv, cGm, cUb, cNxt, cR, cW, cH⟩ := cur
        denoteStmts (CoreState.mk (cEnv.set iv (.scalar (.idx curIv))) cGm cUb cNxt cR cW cH) body)
        lb step (scfForTrips lb ubVal step) st := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hlb hub hstep
  unfold denoteStmt
  dsimp only
  rw [hlb, hub, hstep]
  dsimp only
  rw [if_neg (by omega)]

def LoopInvB (N gx px : Nat) (xs ys : List FVal) (st : CoreState) : Prop :=
  st.env.find? 2 = some (.view { bufId := 2, offset := 0, sizes := [N], strides := [1] }) ∧
  st.env.find? 3 = some (.view { bufId := 3, offset := 0, sizes := [N], strides := [1] }) ∧
  st.env.find? 4 = some (.view { bufId := 4, offset := 0, sizes := [N], strides := [1] }) ∧
  st.env.find? 12 = some (.scalar (.idx 4)) ∧
  st.env.find? 16 = some (.scalar (.idx (Int.ofNat N))) ∧
  st.gm.find? 2 = some (xs.map ElemVal.f32) ∧
  st.gm.find? 3 = some (ys.map ElemVal.f32) ∧
  (∃ ob, st.gm.find? 4 = some ob ∧ ob.length = N) ∧
  (∀ b, b < 1000 → st.ub.find? b = none) ∧
  (∀ a ∈ st.reads, a.1 ≠ 4) ∧
  (∀ w ∈ st.writes, w.1.1 = 4 ∧ (w.1.2 / 4) % gx = px)

def LoopInvA (N gx px : Nat) (xs ys : List FVal) (st : CoreState) : Prop :=
  st.env.find? 2 = some (.view { bufId := 2, offset := 0, sizes := [N], strides := [1] }) ∧
  st.env.find? 3 = some (.view { bufId := 3, offset := 0, sizes := [N], strides := [1] }) ∧
  st.env.find? 4 = some (.scalar (.i32 1)) ∧
  st.env.find? 5 = some (.view { bufId := 4, offset := 0, sizes := [N], strides := [1] }) ∧
  st.env.find? 14 = some (.scalar (.idx 0)) ∧
  st.env.find? 15 = some (.scalar (.idx 4)) ∧
  st.env.find? 19 = some (.scalar (.idx (Int.ofNat N))) ∧
  st.gm.find? 2 = some (xs.map ElemVal.f32) ∧
  st.gm.find? 3 = some (ys.map ElemVal.f32) ∧
  (∃ ob, st.gm.find? 4 = some ob ∧ ob.length = N) ∧
  (∀ b, b < 1000 → st.ub.find? b = none) ∧
  (∀ a ∈ st.reads, a.1 ≠ 4) ∧
  (∀ w ∈ st.writes, w.1.1 = 4 ∧ (w.1.2 / 4) % gx = px)

def LoopRel (N gx px : Nat) (xs ys : List FVal) (stB stA : CoreState) (iv : Int) : Prop :=
  (∃ q : Nat, iv = Int.ofNat (4 * (px + q * gx))) ∧
  LoopInvB N gx px xs ys stB ∧
  LoopInvA N gx px xs ys stA ∧
  stB.writes = stA.writes

def loopBodyB : List Stmt :=
  match beforeKernel.body.drop 7 with
  | Stmt.scfFor _ _ _ _ _ _ b _ :: _ => b
  | _ => []

def loopBodyA : List Stmt :=
  match afterKernel.body.drop 8 with
  | Stmt.scfFor _ _ _ _ _ _ b _ :: _ => b
  | _ => []

private theorem loopBodyB_split :
    loopBodyB =
      loopBodyB.take 8 ++
      [.memrefCopy 26 27] ++
      (loopBodyB.drop 9).take 5 ++
      [.memrefCopy 31 32] ++
      (loopBodyB.drop 15).take 5 ++
      [.bufMaterialize 36 37] := rfl

private theorem loopBodyA_split :
    loopBodyA =
      loopBodyA.take 16 ++
      [.memrefCopy 37 38] ++
      (loopBodyA.drop 17).take 5 ++
      [.memrefCopy 42 43] ++
      (loopBodyA.drop 23).take 9 ++
      [.bufMaterialize 51 52] := rfl

private theorem step_before_body_eq (N gx px q : Nat) (hgx : px < gx) (xs ys : List FVal)
    (hxs : xs.length = N) (hys : ys.length = N)
    (st : CoreState) (hInv : LoopInvB N gx px xs ys st) (hnh : st.halted = false) :
    let base := 4 * (px + q * gx)
    let sz := tile4Len base N
    let xTile := (xs.drop base).take sz
    let yTile := (ys.drop base).take sz
    let tileWrites :=
      if sz = 0 then st.writes
      else recordViewWrites { bufId := 4, offset := Int.ofNat base, sizes := [sz], strides := [1] }
        (List.zipWith (fun x y => ElemVal.f32 (FVal.add x y)) xTile yTile) st.writes
    ∃ st',
      denoteStmts
        { st with env := st.env.set 19 (.scalar (.idx (Int.ofNat base))) }
        loopBodyB = .ok st' ∧
      st'.halted = false ∧
      LoopInvB N gx px xs ys st' ∧
      st'.writes = tileWrites := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  dsimp only at hnh ⊢
  subst hnh
  rcases hInv with ⟨he2, he3, he4, he12, he16, hgm2, hgm3, ⟨ob, hgm4, hoblen⟩, hub, hreads, hwrites⟩
  dsimp only at he2 he3 he4 he12 he16 hgm2 hgm3 hgm4 hub hreads hwrites ⊢
  let base := 4 * (px + q * gx)
  let sz := tile4Len base N
  let xTile := (xs.drop base).take sz
  let yTile := (ys.drop base).take sz
  have hle4 : sz ≤ 4 := tile4Len_le4 base N
  have hxlen : xTile.length = sz := by simp [xTile, List.length_take, List.length_drop, hxs, sz, tile4Len]; omega
  have hylen : yTile.length = sz := by simp [yTile, List.length_take, List.length_drop, hys, sz, tile4Len]; omega
  rw [loopBodyB_split]
  repeat rw [denoteStmts_append]
  dsimp only [loopBodyB, beforeKernel, LinalgVerify.Generated.FlagOSLoopAdd.beforeKernel, List.take, List.drop]
  -- Step 0..7
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefReinterpretCast_of _ 20 2 (.var 19) 4 (.lit 1) (find?_set_skip (by decide) he2) rfl rfl)]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefAlloc_of _ 21 4 true)]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 22 .addi 19 12
    (by env_find_hit)
    (by env_find_hyp he12))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 23 .maxsi 19 16
    (by env_find_hit)
    (by env_find_hyp he16))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 24 .minsi 22 23
    (by env_find_hit)
    (by env_find_hit))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 25 .subi 24 19
    (by env_find_hit)
    (by env_find_hit))]
  dsimp only
  rw [evalScalarBin_addi (Int.ofNat base) 4, before_tile_len_eq base N]
  change _
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 26 20 (.lit 0) (.var 25) 1
    (by env_find_hit) rfl (by env_find_hit))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 27 21 (.lit 0) (.var 25) 1
    (by env_find_hit) rfl (by env_find_hit))]
  rw [denoteStmts_nil]; dsimp only
  by_cases hsz0 : sz = 0
  · -- Zero-length tail iteration
    have hsz0' : tile4Len base N = 0 := hsz0
    rw [hsz0']
    rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_zero _ 26 27 (Int.ofNat base)
      (by env_find_hit)
      (by env_find_hit)
      (ub_find?_lt_1000_of_cons nxt _ ub hub 2 (by decide)) hgm2
      (bufferStore_find?_cons_self ub (1000 + nxt) _))]
    dsimp only
    rw [bufferStore_update_cons_self]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 28 21
      (by env_find_hit)
      (bufferStore_find?_cons_self ub (1000 + nxt) _) (by simp))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefReinterpretCast_of _ 29 3 (.var 19) 4 (.lit 1)
      (by env_find_hyp he3)
      (by env_find_hit) rfl)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefAlloc_of _ 30 4 true)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 31 29 (.lit 0) (.var 25) 1
      (by env_find_hit) rfl (by env_find_hit))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 32 30 (.lit 0) (.var 25) 1
      (by env_find_hit) rfl (by env_find_hit))]
    rw [denoteStmts_nil]; dsimp only
    have hub2 : ∀ b, b < 1000 → BufferStore.find? ((1000 + (nxt + 1), List.replicate 4 ElemVal.undef) :: (1000 + nxt, List.replicate 4 ElemVal.undef) :: ub) b = none :=
      ub_find?_lt_1000_of_cons (nxt + 1) _ _ (ub_find?_lt_1000_of_cons nxt _ ub hub)
    rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_zero _ 31 32 (Int.ofNat base)
      (by env_find_hit)
      (by env_find_hit)
      (hub2 3 (by decide)) hgm3 (bufferStore_find?_cons_self _ (1000 + (nxt + 1)) _))]
    dsimp only
    rw [bufferStore_update_cons_self]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 33 30
      (by env_find_hit)
      (bufferStore_find?_cons_self _ (1000 + (nxt + 1)) _) (by simp))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorBin_pad4 (xs := ([] : List FVal)) (ys := ([] : List FVal)) _ 34 .addf 28 33
      (by env_find_hit)
      (by env_find_hit) rfl (by decide))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefReinterpretCast_of _ 35 4 (.var 19) 4 (.lit 1)
      (by env_find_hyp he4)
      (by env_find_hit) rfl)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorExtractSlice_pad4 _ 36 34 (.lit 0) (.var 25) 0
      (by env_find_hit) rfl (by env_find_hit) rfl (by decide))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 37 35 (.lit 0) (.var 25) 1
      (by env_find_hit) rfl (by env_find_hit))]
    rw [denoteStmts_nil]; dsimp only
    have hub3 : ∀ b, b < 1000 → BufferStore.find? ((1000 + (nxt + 1), List.replicate 4 ElemVal.undef) :: (1000 + nxt, List.replicate 4 ElemVal.undef) :: ub) b = none :=
      hub2
    refine exists_of_denoteStmts_materialize_global_zero _ 36 37 (Int.ofNat base) _ rfl
      (by env_find_hit) (by env_find_hit) (hub3 4 (by decide)) hgm4 ?_
    intro gm' ob' hgm4' hoblen' hgm_other
    refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨ob', hgm4', by omega⟩, hub3, hreads, hwrites⟩, ?_⟩
    · env_find_hyp he2
    · env_find_hyp he3
    · env_find_hyp he4
    · env_find_hyp he12
    · env_find_hyp he16
    · rw [hgm_other 2 (by decide)]; exact hgm2
    · rw [hgm_other 3 (by decide)]; exact hgm3
    · rfl
  · -- Positive tail iteration
    have hbounds : base + sz ≤ N := tile4Len_pos_bounds (by omega)
    have hxtpad : (padTile4 (xTile.map ElemVal.f32)).length = 4 := padTile4_length (by simp [hxlen]; exact hle4)
    have hytpad : (padTile4 (yTile.map ElemVal.f32)).length = 4 := padTile4_length (by simp [hylen]; exact hle4)
    rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_gm_to_ub4_pad _ 26 27 base sz
      (by env_find_hit)
      (by env_find_hit)
      (ub_find?_lt_1000_of_cons nxt _ ub hub 2 (by decide)) hgm2
      (bufferStore_find?_cons_self ub (1000 + nxt) _) (by omega) hle4)]
    dsimp only
    rw [bufferStore_update_cons_self]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 28 21
      (by env_find_hit)
      (bufferStore_find?_cons_self ub (1000 + nxt) _) hxtpad)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefReinterpretCast_of _ 29 3 (.var 19) 4 (.lit 1)
      (by env_find_hyp he3)
      (by env_find_hit) rfl)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefAlloc_of _ 30 4 true)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 31 29 (.lit 0) (.var 25) 1
      (by env_find_hit) rfl (by env_find_hit))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 32 30 (.lit 0) (.var 25) 1
      (by env_find_hit) rfl (by env_find_hit))]
    rw [denoteStmts_nil]; dsimp only
    have hub2 : ∀ b, b < 1000 → BufferStore.find? ((1000 + (nxt + 1), List.replicate 4 ElemVal.undef) :: (1000 + nxt, padTile4 (xTile.map ElemVal.f32)) :: ub) b = none :=
      ub_find?_lt_1000_of_cons (nxt + 1) _ _ (ub_find?_lt_1000_of_cons nxt _ ub hub)
    rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_gm_to_ub4_pad _ 31 32 base sz
      (by env_find_hit)
      (by env_find_hit)
      (hub2 3 (by decide)) hgm3
      (bufferStore_find?_cons_self _ (1000 + (nxt + 1)) _) (by omega) hle4)]
    dsimp only
    rw [bufferStore_update_cons_self]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 33 30
      (by env_find_hit)
      (bufferStore_find?_cons_self _ (1000 + (nxt + 1)) _) hytpad)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorBin_pad4 _ 34 .addf 28 33
      (by env_find_hit)
      (by env_find_hit) (by simp [hxlen, hylen]) (by simp [hxlen]; exact hle4))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefReinterpretCast_of _ 35 4 (.var 19) 4 (.lit 1)
      (by env_find_hyp he4)
      (by env_find_hit) rfl)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorExtractSlice_pad4 _ 36 34 (.lit 0) (.var 25) sz
      (by env_find_hit) rfl
      (by env_find_hit)
      (by simp [hxlen, hylen]) hle4)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 37 35 (.lit 0) (.var 25) 1
      (by env_find_hit) rfl (by env_find_hit))]
    rw [denoteStmts_nil]; dsimp only
    have hub3 : ∀ b, b < 1000 → BufferStore.find? ((1000 + (nxt + 1), padTile4 (yTile.map ElemVal.f32)) :: (1000 + nxt, padTile4 (xTile.map ElemVal.f32)) :: ub) b = none :=
      ub_find?_lt_1000_of_cons (nxt + 1) _ _ (ub_find?_lt_1000_of_cons nxt _ ub hub)
    refine exists_of_denoteStmts_materialize_global _ 36 37 base sz
      ((List.zipWith (evalTensorBin .addf) xTile yTile).map ElemVal.f32) _ rfl
      (by env_find_hit) (by env_find_hit) (hub3 4 (by decide)) hgm4
      (by simp [hxlen, hylen]) (by omega) (checkNoUndef_map_f32 _ _ _) ?_
    intro gm' ob' hgm4' hoblen' hgm_other
    have hzw : (List.zipWith (evalTensorBin .addf) xTile yTile).map ElemVal.f32 =
        List.zipWith (fun x y => ElemVal.f32 (FVal.add x y)) xTile yTile := by
      have h : ∀ a b : List FVal, (List.zipWith FVal.add a b).map ElemVal.f32 = List.zipWith (fun x y => ElemVal.f32 (FVal.add x y)) a b := by
        intro a b; induction a generalizing b with | nil => cases b <;> rfl | cons _ _ ih => cases b with | nil => rfl | cons _ _ => exact congrArg (_ :: ·) (ih _)
      exact h _ _
    have hreads' : ∀ a ∈ (rd ++ ({ bufId := 2, offset := Int.ofNat base, sizes := [sz], strides := [1] } : MemRefView).addrs1D) ++
        ({ bufId := 3, offset := Int.ofNat base, sizes := [sz], strides := [1] } : MemRefView).addrs1D, a.1 ≠ 4 := by
      intro a ha
      simp only [List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · exact hreads a ha
      · have hb := addrs1D_mem_bufId rfl ⟨base, rfl⟩ ha; dsimp only at hb; rw [hb]; decide
      · have hb := addrs1D_mem_bufId rfl ⟨base, rfl⟩ ha; dsimp only at hb; rw [hb]; decide
    have hwrites' : ∀ w ∈ recordViewWrites { bufId := 4, offset := Int.ofNat base, sizes := [sz], strides := [1] }
        ((List.zipWith (evalTensorBin .addf) xTile yTile).map ElemVal.f32) wr,
        w.1.1 = 4 ∧ (w.1.2 / 4) % gx = px := by
      intro w hw
      have hw' := recordViewWrites_mem_addr (off := base) rfl rfl hw
      rcases hw' with hwr | ⟨hb, hlo, hhi⟩
      · exact hwrites w hwr
      · simp only [MemRefView.size1D] at hhi
        have hdiv : w.1.2 / 4 = px + q * gx := by omega
        refine ⟨hb, ?_⟩
        rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgx]
    refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨ob', hgm4', by omega⟩, hub3, hreads', hwrites'⟩, ?_⟩
    · env_find_hyp he2
    · env_find_hyp he3
    · env_find_hyp he4
    · env_find_hyp he12
    · env_find_hyp he16
    · rw [hgm_other 2 (by decide)]; exact hgm2
    · rw [hgm_other 3 (by decide)]; exact hgm3
    · rw [if_neg (show tile4Len (4 * (px + q * gx)) N ≠ 0 from hsz0), hzw]

private theorem step_after_body_eq (N gx px q : Nat) (hgx : px < gx) (xs ys : List FVal)
    (hxs : xs.length = N) (hys : ys.length = N)
    (st : CoreState) (hInv : LoopInvA N gx px xs ys st) (hnh : st.halted = false) :
    let base := 4 * (px + q * gx)
    let sz := tile4Len base N
    let xTile := (xs.drop base).take sz
    let yTile := (ys.drop base).take sz
    let tileWrites :=
      if sz = 0 then st.writes
      else recordViewWrites { bufId := 4, offset := Int.ofNat base, sizes := [sz], strides := [1] }
        (List.zipWith (fun x y => ElemVal.f32 (FVal.add x y)) xTile yTile) st.writes
    ∃ st',
      denoteStmts
        { st with env := st.env.set 22 (.scalar (.idx (Int.ofNat base))) }
        loopBodyA = .ok st' ∧
      st'.halted = false ∧
      LoopInvA N gx px xs ys st' ∧
      st'.writes = tileWrites := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  dsimp only at hnh ⊢
  subst hnh
  rcases hInv with ⟨he2, he3, he4, he5, he14, he15, he19, hgm2, hgm3, ⟨ob, hgm4, hoblen⟩, hub, hreads, hwrites⟩
  dsimp only at he2 he3 he4 he5 he14 he15 he19 hgm2 hgm3 hgm4 hub hreads hwrites ⊢
  let base := 4 * (px + q * gx)
  let sz := tile4Len base N
  let xTile := (xs.drop base).take sz
  let yTile := (ys.drop base).take sz
  have hle4 : sz ≤ 4 := tile4Len_le4 base N
  have hxlen : xTile.length = sz := by simp [xTile, List.length_take, List.length_drop, hxs, sz, tile4Len]; omega
  have hylen : yTile.length = sz := by simp [yTile, List.length_take, List.length_drop, hys, sz, tile4Len]; omega
  rw [loopBodyA_split]
  repeat rw [denoteStmts_append]
  dsimp only [loopBodyA, afterKernel, LinalgVerify.Generated.FlagOSLoopAdd.afterKernel, List.take, List.drop]
  -- Step 0..15 (vars 23..38)
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefReinterpretCast_of _ 23 2 (.var 22) 4 (.lit 1) (find?_set_skip (by decide) he2) rfl rfl)]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefAlloc_of _ 24 4 true)]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 25 .addi 22 15
    (by env_find_hit)
    (by env_find_hyp he15))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 26 .maxsi 22 14
    (by env_find_hit)
    (by env_find_hyp he14))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 27 .minsi 25 26
    (by env_find_hit)
    (by env_find_hit))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 28 .subi 27 22
    (by env_find_hit)
    (by env_find_hit))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 29 .subi 25 27
    (by env_find_hit)
    (by env_find_hit))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 30 .maxsi 22 19
    (by env_find_hit)
    (by env_find_hyp he19))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 31 .minsi 25 30
    (by env_find_hit)
    (by env_find_hit))]
  dsimp only
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 32 .subi 31 22
    (by env_find_hit)
    (by env_find_hit))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 33 .maxsi 28 14
    (by env_find_hit)
    (by env_find_hyp he14))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 34 .addi 28 29
    (by env_find_hit)
    (by env_find_hit))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 35 .minsi 34 32
    (by env_find_hit)
    (by env_find_hit))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_scalarBin_of _ 36 .subi 35 33
    (by env_find_hit)
    (by env_find_hit))]
  dsimp only
  rw [evalScalarBin_addi (Int.ofNat base) 4, after_tile_len_eq base N, after_tile_offset_zero base]
  change _
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 37 23 (.var 33) (.var 36) 1
    (by env_find_hit)
    (by env_find_hit)
    (by env_find_hit))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 38 24 (.var 33) (.var 36) 1
    (by env_find_hit)
    (by env_find_hit)
    (by env_find_hit))]
  rw [denoteStmts_nil]; dsimp only
  by_cases hsz0 : sz = 0
  · have hsz0' : tile4Len base N = 0 := hsz0
    rw [hsz0']
    rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_zero _ 37 38 (Int.ofNat base)
      (by env_find_hit)
      (by env_find_hit)
      (ub_find?_lt_1000_of_cons nxt _ ub hub 2 (by decide)) hgm2
      (bufferStore_find?_cons_self ub (1000 + nxt) _))]
    dsimp only
    rw [bufferStore_update_cons_self]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 39 24
      (by env_find_hit)
      (bufferStore_find?_cons_self ub (1000 + nxt) _) (by simp))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefReinterpretCast_of _ 40 3 (.var 22) 4 (.lit 1)
      (by env_find_hyp he3)
      (by env_find_hit) rfl)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefAlloc_of _ 41 4 true)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 42 40 (.var 33) (.var 36) 1
      (by env_find_hit)
      (by env_find_hit)
      (by env_find_hit))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 43 41 (.var 33) (.var 36) 1
      (by env_find_hit)
      (by env_find_hit)
      (by env_find_hit))]
    rw [denoteStmts_nil]; dsimp only
    have hub2 : ∀ b, b < 1000 → BufferStore.find? ((1000 + (nxt + 1), List.replicate 4 ElemVal.undef) :: (1000 + nxt, List.replicate 4 ElemVal.undef) :: ub) b = none :=
      ub_find?_lt_1000_of_cons (nxt + 1) _ _ (ub_find?_lt_1000_of_cons nxt _ ub hub)
    rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_zero _ 42 43 (Int.ofNat base)
      (by env_find_hit)
      (by env_find_hit)
      (hub2 3 (by decide)) hgm3 (bufferStore_find?_cons_self _ (1000 + (nxt + 1)) _))]
    dsimp only
    rw [bufferStore_update_cons_self]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 44 41
      (by env_find_hit)
      (bufferStore_find?_cons_self _ (1000 + (nxt + 1)) _) (by simp))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_cast_sitofp _ 45 4
      (by env_find_hyp he4))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorEmpty_of _ 46 4)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_linalgFillTensor _ 47 45 4
      (by env_find_hit))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorBin_pad4_fillRight (xs := ([] : List FVal)) _ 48 .mulf 44 47
      (by env_find_hit)
      (by env_find_hit) (by decide))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorBin_pad4 (xs := ([] : List FVal)) (ys := ([] : List FVal)) _ 49 .addf 39 48
      (by env_find_hit)
      (by env_find_hit) rfl (by decide))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefReinterpretCast_of _ 50 5 (.var 22) 4 (.lit 1)
      (by env_find_hyp he5)
      (by env_find_hit) rfl)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorExtractSlice_pad4 _ 51 49 (.var 33) (.var 36) 0
      (by env_find_hit)
      (by env_find_hit)
      (by env_find_hit) rfl (by decide))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 52 50 (.var 33) (.var 36) 1
      (by env_find_hit)
      (by env_find_hit)
      (by env_find_hit))]
    rw [denoteStmts_nil]; dsimp only
    refine exists_of_denoteStmts_materialize_global_zero _ 51 52 (Int.ofNat base) _ rfl
      (by env_find_hit) (by env_find_hit) (hub2 4 (by decide)) hgm4 ?_
    intro gm' ob' hgm4' hoblen' hgm_other
    refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨ob', hgm4', by omega⟩, hub2, hreads, hwrites⟩, ?_⟩
    · env_find_hyp he2
    · env_find_hyp he3
    · env_find_hyp he4
    · env_find_hyp he5
    · env_find_hyp he14
    · env_find_hyp he15
    · env_find_hyp he19
    · rw [hgm_other 2 (by decide)]; exact hgm2
    · rw [hgm_other 3 (by decide)]; exact hgm3
    · rfl
  · have hbounds : base + sz ≤ N := tile4Len_pos_bounds (by omega)
    have hxtpad : (padTile4 (xTile.map ElemVal.f32)).length = 4 := padTile4_length (by simp [hxlen]; exact hle4)
    have hytpad : (padTile4 (yTile.map ElemVal.f32)).length = 4 := padTile4_length (by simp [hylen]; exact hle4)
    rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_gm_to_ub4_pad _ 37 38 base sz
      (by env_find_hit)
      (by env_find_hit)
      (ub_find?_lt_1000_of_cons nxt _ ub hub 2 (by decide)) hgm2
      (bufferStore_find?_cons_self ub (1000 + nxt) _) (by omega) hle4)]
    dsimp only
    rw [bufferStore_update_cons_self]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 39 24
      (by env_find_hit)
      (bufferStore_find?_cons_self ub (1000 + nxt) _) hxtpad)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefReinterpretCast_of _ 40 3 (.var 22) 4 (.lit 1)
      (by env_find_hyp he3)
      (by env_find_hit) rfl)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefAlloc_of _ 41 4 true)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 42 40 (.var 33) (.var 36) 1
      (by env_find_hit)
      (by env_find_hit)
      (by env_find_hit))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 43 41 (.var 33) (.var 36) 1
      (by env_find_hit)
      (by env_find_hit)
      (by env_find_hit))]
    rw [denoteStmts_nil]; dsimp only
    have hub2 : ∀ b, b < 1000 → BufferStore.find? ((1000 + (nxt + 1), List.replicate 4 ElemVal.undef) :: (1000 + nxt, padTile4 (xTile.map ElemVal.f32)) :: ub) b = none :=
      ub_find?_lt_1000_of_cons (nxt + 1) _ _ (ub_find?_lt_1000_of_cons nxt _ ub hub)
    rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_memrefCopy_gm_to_ub4_pad _ 42 43 base sz
      (by env_find_hit)
      (by env_find_hit)
      (hub2 3 (by decide)) hgm3
      (bufferStore_find?_cons_self _ (1000 + (nxt + 1)) _) (by omega) hle4)]
    dsimp only
    rw [bufferStore_update_cons_self]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 44 41
      (by env_find_hit)
      (bufferStore_find?_cons_self _ (1000 + (nxt + 1)) _) hytpad)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_cast_sitofp _ 45 4
      (by env_find_hyp he4))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorEmpty_of _ 46 4)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_linalgFillTensor _ 47 45 4
      (by env_find_hit))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorBin_pad4_fillRight _ 48 .mulf 44 47
      (by env_find_hit)
      (by env_find_hit) (by simp [hylen]; exact hle4))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorBin_pad4 _ 49 .addf 39 48
      (by env_find_hit)
      (by env_find_hit) (by simp [hxlen, hylen]) (by simp [hxlen]; exact hle4))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefReinterpretCast_of _ 50 5 (.var 22) 4 (.lit 1)
      (by env_find_hyp he5)
      (by env_find_hit) rfl)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorExtractSlice_pad4 _ 51 49 (.var 33) (.var 36) sz
      (by env_find_hit)
      (by env_find_hit)
      (by env_find_hit) (by simp [hxlen, hylen]) hle4)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_of _ 52 50 (.var 33) (.var 36) 1
      (by env_find_hit)
      (by env_find_hit)
      (by env_find_hit))]
    rw [denoteStmts_nil]; dsimp only
    have hub3 : ∀ b, b < 1000 → BufferStore.find? ((1000 + (nxt + 1), padTile4 (yTile.map ElemVal.f32)) :: (1000 + nxt, padTile4 (xTile.map ElemVal.f32)) :: ub) b = none :=
      ub_find?_lt_1000_of_cons (nxt + 1) _ _ (ub_find?_lt_1000_of_cons nxt _ ub hub)
    refine exists_of_denoteStmts_materialize_global _ 51 52 base sz
      ((List.zipWith (evalTensorBin .addf) xTile (yTile.map (fun y => evalTensorBin .mulf y (FVal.ofInt 1)))).map ElemVal.f32) _ rfl
      (by env_find_hit) (by env_find_hit) (hub3 4 (by decide)) hgm4
      (by simp [hxlen, hylen]) (by omega) (checkNoUndef_map_f32 _ _ _) ?_
    intro gm' ob' hgm4' hoblen' hgm_other
    have hzw : (List.zipWith (evalTensorBin .addf) xTile (yTile.map (fun y => evalTensorBin .mulf y (FVal.ofInt 1)))).map ElemVal.f32 =
        List.zipWith (fun x y => ElemVal.f32 (FVal.add x y)) xTile yTile := by
      have h : ∀ a b : List FVal,
          (List.zipWith (evalTensorBin .addf) a (b.map (fun y => evalTensorBin .mulf y (FVal.ofInt 1)))).map ElemVal.f32 =
          List.zipWith (fun x y => ElemVal.f32 (FVal.add x y)) a b := by
        intro a b
        induction a generalizing b with
        | nil => cases b <;> rfl
        | cons x xs ih =>
            cases b with
            | nil => rfl
            | cons y ys =>
                have h1 : evalTensorBin .addf x (evalTensorBin .mulf y (FVal.ofInt 1)) = FVal.add x y := by
                  show FVal.add x (FVal.mul y FVal.one) = FVal.add x y
                  rw [FVal.mul_one]
                dsimp only [List.map, List.zipWith]
                rw [h1, ih ys]
      exact h _ _
    have hreads' : ∀ a ∈ (rd ++ ({ bufId := 2, offset := Int.ofNat base, sizes := [sz], strides := [1] } : MemRefView).addrs1D) ++
        ({ bufId := 3, offset := Int.ofNat base, sizes := [sz], strides := [1] } : MemRefView).addrs1D, a.1 ≠ 4 := by
      intro a ha
      simp only [List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · exact hreads a ha
      · have hb := addrs1D_mem_bufId rfl ⟨base, rfl⟩ ha; dsimp only at hb; rw [hb]; decide
      · have hb := addrs1D_mem_bufId rfl ⟨base, rfl⟩ ha; dsimp only at hb; rw [hb]; decide
    have hwrites' : ∀ w ∈ recordViewWrites { bufId := 4, offset := Int.ofNat base, sizes := [sz], strides := [1] }
        ((List.zipWith (evalTensorBin .addf) xTile (yTile.map (fun y => evalTensorBin .mulf y (FVal.ofInt 1)))).map ElemVal.f32) wr,
        w.1.1 = 4 ∧ (w.1.2 / 4) % gx = px := by
      intro w hw
      have hw' := recordViewWrites_mem_addr (off := base) rfl rfl hw
      rcases hw' with hwr | ⟨hb, hlo, hhi⟩
      · exact hwrites w hwr
      · simp only [MemRefView.size1D] at hhi
        have hdiv : w.1.2 / 4 = px + q * gx := by omega
        refine ⟨hb, ?_⟩
        rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgx]
    refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨ob', hgm4', by omega⟩, hub3, hreads', hwrites'⟩, ?_⟩
    · env_find_hyp he2
    · env_find_hyp he3
    · env_find_hyp he4
    · env_find_hyp he5
    · env_find_hyp he14
    · env_find_hyp he15
    · env_find_hyp he19
    · rw [hgm_other 2 (by decide)]; exact hgm2
    · rw [hgm_other 3 (by decide)]; exact hgm3
    · rw [if_neg (show tile4Len (4 * (px + q * gx)) N ≠ 0 from hsz0), hzw]

private theorem step_rel_loop (N gx px : Nat) (hgx : px < gx) (xs ys : List FVal)
    (hxs : xs.length = N) (hys : ys.length = N)
    (stB stA : CoreState) (iv : Int)
    (hRel : LoopRel N gx px xs ys stB stA iv)
    (hb : stB.halted = false) (ha : stA.halted = false) :
    ∃ stB' stA',
      (let ⟨cEnv, cGm, cUb, cNxt, cR, cW, cH⟩ := stB
       denoteStmts (CoreState.mk (cEnv.set 19 (.scalar (.idx iv))) cGm cUb cNxt cR cW cH) loopBodyB) = .ok stB' ∧
      (let ⟨cEnv, cGm, cUb, cNxt, cR, cW, cH⟩ := stA
       denoteStmts (CoreState.mk (cEnv.set 22 (.scalar (.idx iv))) cGm cUb cNxt cR cW cH) loopBodyA) = .ok stA' ∧
      stB'.halted = false ∧ stA'.halted = false ∧
      LoopRel N gx px xs ys stB' stA' (iv + Int.ofNat (4 * gx)) := by
  rcases hRel with ⟨⟨q, rfl⟩, hInvB, hInvA, hwr_eq⟩
  rcases step_before_body_eq N gx px q hgx xs ys hxs hys stB hInvB hb with
    ⟨stB', okB, hb', hInvB', hwrB'⟩
  rcases step_after_body_eq N gx px q hgx xs ys hxs hys stA hInvA ha with
    ⟨stA', okA, ha', hInvA', hwrA'⟩
  refine ⟨stB', stA', okB, okA, hb', ha', ?_, hInvB', hInvA', ?_⟩
  · refine ⟨q + 1, ?_⟩
    have h1 : Int.ofNat (4 * (px + q * gx)) + Int.ofNat (4 * gx) = Int.ofNat (4 * (px + (q + 1) * gx)) := by
      change ((4 * (px + q * gx) : Nat) : Int) + ((4 * gx : Nat) : Int) = ((4 * (px + (q + 1) * gx) : Nat) : Int)
      rw [← Int.natCast_add]
      congr 1
      rw [← Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    exact h1
  · rw [hwrB', hwrA', hwr_eq]

theorem parametric_loop_grid_equiv (N gx : Nat) (hgx : 0 < gx) (xs ys : List FVal)
    (hxs : xs.length = N) (hys : ys.length = N) :
    denoteGridOutput beforeKernel { gx := gx, gy := 1, gz := 1 }
      (bindCorePid (beforeBaseEnv N gx) 9 10 11)
      (mkLoopAddStore (xs.map ElemVal.f32) (ys.map ElemVal.f32) N) 4
    = denoteGridOutput afterKernel { gx := gx, gy := 1, gz := 1 }
      (bindCorePid (afterBaseEnv N gx) 11 12 13)
      (mkLoopAddStore (xs.map ElemVal.f32) (ys.map ElemVal.f32) N) 4 := by
  let gm0 := mkLoopAddStore (xs.map ElemVal.f32) (ys.map ElemVal.f32) N
  let grid : GridDim := { gx := gx, gy := 1, gz := 1 }
  have hperCore : ∀ c ∈ grid.allCores,
      ∃ eB eA,
        denoteCore beforeKernel (grid.linearId c) (bindCorePid (beforeBaseEnv N gx) 9 10 11 c) gm0 = .ok eB ∧
        denoteCore afterKernel (grid.linearId c) (bindCorePid (afterBaseEnv N gx) 11 12 13 c) gm0 = .ok eA ∧
        eB.writes = eA.writes ∧
        (∀ a ∈ eB.reads, a.1 ≠ 4) ∧
        (∀ a ∈ eB.writeAddrs, a.1 = 4 ∧ (a.2 / 4) % gx = c.px) ∧
        (∀ a ∈ eA.reads, a.1 ≠ 4) ∧
        (∀ a ∈ eA.writeAddrs, a.1 = 4 ∧ (a.2 / 4) % gx = c.px) := by
    intro c hc
    rw [GridDim.allCores_1d, List.mem_map] at hc
    rcases hc with ⟨px, hpx_mem, rfl⟩
    have hpx : px < gx := List.mem_range.mp hpx_mem
    have hlin : grid.linearId { px := px, py := 0, pz := 0 } = px := by
      simp [GridDim.linearId, grid]
    rw [hlin]
    have hmul4 : (Int.ofNat px) * 4 = Int.ofNat (4 * px) := by simp [Int.mul_comm]
    have hstep4 : (Int.ofNat gx) * 4 = Int.ofNat (4 * gx) := by simp [Int.mul_comm]
    have hstepPos : ¬(Int.ofNat (4 * gx) ≤ 0) := by
      change ¬((4 * gx : Nat) : Int) ≤ 0; omega
    let initB := CoreState.mk (bindCorePid (beforeBaseEnv N gx) 9 10 11 { px := px, py := 0, pz := 0 }) gm0 [] 0 [] [] false
    let initA := CoreState.mk (bindCorePid (afterBaseEnv N gx) 11 12 13 { px := px, py := 0, pz := 0 }) gm0 [] 0 [] [] false
    have hpreB : denoteStmts initB (beforeKernel.body.take 7) =
        .ok (CoreState.mk
          (([(18, .scalar (.idx ((Int.ofNat gx) * 4))),
             (17, .scalar (.idx ((Int.ofNat gx) * 4))),
             (16, .scalar (.idx (Int.ofNat N))),
             (15, .scalar (.idx ((Int.ofNat px) * 4))),
             (14, .scalar (.idx ((Int.ofNat px) * 4))),
             (13, .scalar (.i32 4)),
             (12, .scalar (.idx 4))] ++ initB.env))
          gm0 [] 0 [] [] false) := rfl
    have hpreA : denoteStmts initA (afterKernel.body.take 8) =
        .ok (CoreState.mk
          (([(21, .scalar (.idx ((Int.ofNat gx) * 4))),
             (20, .scalar (.idx ((Int.ofNat gx) * 4))),
             (19, .scalar (.idx (Int.ofNat N))),
             (18, .scalar (.idx ((Int.ofNat px) * 4))),
             (17, .scalar (.idx ((Int.ofNat px) * 4))),
             (16, .scalar (.i32 4)),
             (15, .scalar (.idx 4)),
             (14, .scalar (.idx 0))] ++ initA.env))
          gm0 [] 0 [] [] false) := rfl
    rw [hmul4, hstep4] at hpreB hpreA
    let stB0 := CoreState.mk
      ([(18, .scalar (.idx (Int.ofNat (4 * gx)))),
        (17, .scalar (.idx (Int.ofNat (4 * gx)))),
        (16, .scalar (.idx (Int.ofNat N))),
        (15, .scalar (.idx (Int.ofNat (4 * px)))),
        (14, .scalar (.idx (Int.ofNat (4 * px)))),
        (13, .scalar (.i32 4)),
        (12, .scalar (.idx 4))] ++ initB.env)
      gm0 [] 0 [] [] false
    let stA0 := CoreState.mk
      ([(21, .scalar (.idx (Int.ofNat (4 * gx)))),
        (20, .scalar (.idx (Int.ofNat (4 * gx)))),
        (19, .scalar (.idx (Int.ofNat N))),
        (18, .scalar (.idx (Int.ofNat (4 * px)))),
        (17, .scalar (.idx (Int.ofNat (4 * px)))),
        (16, .scalar (.i32 4)),
        (15, .scalar (.idx 4)),
        (14, .scalar (.idx 0))] ++ initA.env)
      gm0 [] 0 [] [] false
    have hRel0 : LoopRel N gx px xs ys stB0 stA0 (Int.ofNat (4 * px)) := by
      refine ⟨⟨0, by simp⟩, ?_, ?_, rfl⟩
      · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨List.replicate N (.f32 FVal.zero), rfl, by simp⟩,
          fun _ _ => rfl, ?_, ?_⟩
        · intro _ ha; simp [stB0] at ha
        · intro _ hw; simp [stB0] at hw
      · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨List.replicate N (.f32 FVal.zero), rfl, by simp⟩,
          fun _ _ => rfl, ?_, ?_⟩
        · intro _ ha; simp [stA0] at ha
        · intro _ hw; simp [stA0] at hw
    let trips := scfForTrips (Int.ofNat (4 * px)) (Int.ofNat N) (Int.ofNat (4 * gx))
    rcases runForTrips_rel (LoopRel N gx px xs ys)
        (fun cur curIv =>
          let ⟨cEnv, cGm, cUb, cNxt, cR, cW, cH⟩ := cur
          denoteStmts (CoreState.mk (cEnv.set 19 (.scalar (.idx curIv))) cGm cUb cNxt cR cW cH) loopBodyB)
        (fun cur curIv =>
          let ⟨cEnv, cGm, cUb, cNxt, cR, cW, cH⟩ := cur
          denoteStmts (CoreState.mk (cEnv.set 22 (.scalar (.idx curIv))) cGm cUb cNxt cR cW cH) loopBodyA)
        (Int.ofNat (4 * gx))
        (step_rel_loop N gx px hpx xs ys hxs hys)
        trips (Int.ofNat (4 * px)) stB0 stA0 hRel0 rfl rfl with
      ⟨stBf, stAf, okForB, okForA, hbf, haf, _, hInvBf, hInvAf, hwrEq⟩
    have hforB : denoteStmt stB0 (.scfFor none 19 (.var 15) (.var 16) (.var 18) none loopBodyB none) = .ok stBf := by
      rw [denoteStmt_scfFor_noIter _ 19 (.var 15) (.var 16) (.var 18) loopBodyB rfl rfl rfl (by change 0 < ((4 * gx : Nat) : Int); omega)]
      exact okForB
    have hforA : denoteStmt stA0 (.scfFor none 22 (.var 18) (.var 19) (.var 21) none loopBodyA none) = .ok stAf := by
      rw [denoteStmt_scfFor_noIter _ 22 (.var 18) (.var 19) (.var 21) loopBodyA rfl rfl rfl (by change 0 < ((4 * gx : Nat) : Int); omega)]
      exact okForA
    have hsplitB : beforeKernel.body = beforeKernel.body.take 7 ++
        [.scfFor none 19 (.var 15) (.var 16) (.var 18) none loopBodyB none, .ret] := by
      unfold loopBodyB; rfl
    have hsplitA : afterKernel.body = afterKernel.body.take 8 ++
        [.scfFor none 22 (.var 18) (.var 19) (.var 21) none loopBodyA none, .ret] := by
      unfold loopBodyA; rfl
    have hcoreB : denoteCore beforeKernel px (bindCorePid (beforeBaseEnv N gx) 9 10 11 { px := px, py := 0, pz := 0 }) gm0 =
        .ok { coreIdx := px, reads := stBf.reads, writes := stBf.writes } := by
      unfold denoteCore
      change (match denoteStmts initB beforeKernel.body with | Except.error e => Except.error e | Except.ok ⟨_, _, _, _, rd, wr, _⟩ => Except.ok ({ coreIdx := px, reads := rd, writes := wr } : CoreEffect)) = _
      rw [hsplitB, denoteStmts_append, hpreB]
      dsimp only
      rw [denoteStmts_cons_false _ _ _ _ rfl hforB, denoteStmts_cons_false _ _ _ _ hbf rfl, denoteStmts_nil]
    have hcoreA : denoteCore afterKernel px (bindCorePid (afterBaseEnv N gx) 11 12 13 { px := px, py := 0, pz := 0 }) gm0 =
        .ok { coreIdx := px, reads := stAf.reads, writes := stAf.writes } := by
      unfold denoteCore
      change (match denoteStmts initA afterKernel.body with | Except.error e => Except.error e | Except.ok ⟨_, _, _, _, rd, wr, _⟩ => Except.ok ({ coreIdx := px, reads := rd, writes := wr } : CoreEffect)) = _
      rw [hsplitA, denoteStmts_append, hpreA]
      dsimp only
      rw [denoteStmts_cons_false _ _ _ _ rfl hforA, denoteStmts_cons_false _ _ _ _ haf rfl, denoteStmts_nil]
    rcases hInvBf with ⟨_, _, _, _, _, _, _, _, _, hrdB, hwrB⟩
    rcases hInvAf with ⟨_, _, _, _, _, _, _, _, _, _, _, hrdA, hwrA⟩
    refine ⟨{ coreIdx := px, reads := stBf.reads, writes := stBf.writes },
            { coreIdx := px, reads := stAf.reads, writes := stAf.writes },
            hcoreB, hcoreA, hwrEq, hrdB, writeAddrs_mem_of_writes hwrB, hrdA, writeAddrs_mem_of_writes hwrA⟩
  let specB : CoreId → CoreEffect := fun c =>
    match denoteCore beforeKernel (grid.linearId c) (bindCorePid (beforeBaseEnv N gx) 9 10 11 c) gm0 with
    | .ok e => e
    | .error _ => { coreIdx := 0, reads := [], writes := [] }
  let specA : CoreId → CoreEffect := fun c =>
    match denoteCore afterKernel (grid.linearId c) (bindCorePid (afterBaseEnv N gx) 11 12 13 c) gm0 with
    | .ok e => e
    | .error _ => { coreIdx := 0, reads := [], writes := [] }
  have hB : ∀ c ∈ grid.allCores,
      denoteCore beforeKernel (grid.linearId c) (bindCorePid (beforeBaseEnv N gx) 9 10 11 c) gm0 = .ok (specB c) := by
    intro c hc
    rcases hperCore c hc with ⟨eB, _, okB, _, _, _, _, _, _⟩
    simp [specB, okB]
  have hA : ∀ c ∈ grid.allCores,
      denoteCore afterKernel (grid.linearId c) (bindCorePid (afterBaseEnv N gx) 11 12 13 c) gm0 = .ok (specA c) := by
    intro c hc
    rcases hperCore c hc with ⟨_, eA, _, okA, _, _, _, _, _⟩
    simp [specA, okA]
  have hpartB : ∀ c ∈ grid.allCores,
      (∀ a ∈ (specB c).reads, a.1 ≠ 4) ∧
      (∀ a ∈ (specB c).writeAddrs, a.1 = 4 ∧ (a.2 / 4) % gx = c.px) := by
    intro c hc
    rcases hperCore c hc with ⟨eB, _, okB, _, _, rB, wB, _, _⟩
    simp only [specB, okB]
    exact ⟨rB, wB⟩
  have hpartA : ∀ c ∈ grid.allCores,
      (∀ a ∈ (specA c).reads, a.1 ≠ 4) ∧
      (∀ a ∈ (specA c).writeAddrs, a.1 = 4 ∧ (a.2 / 4) % gx = c.px) := by
    intro c hc
    rcases hperCore c hc with ⟨_, eA, _, okA, _, _, _, rA, wA⟩
    simp only [specA, okA]
    exact ⟨rA, wA⟩
  have hsepB : separated (grid.allCores.map specB) = true :=
    separated_1d_of_mod_partition gx specB 4 hpartB
  have hsepA : separated (grid.allCores.map specA) = true :=
    separated_1d_of_mod_partition gx specA 4 hpartA
  have hw_eq : ∀ c ∈ grid.allCores, (specB c).writes = (specA c).writes := by
    intro c hc
    rcases hperCore c hc with ⟨eB, eA, okB, okA, hweq, _, _, _, _⟩
    simp only [specB, specA, okB, okA]
    exact hweq
  exact denoteGridOutput_eq_of_core_writes_eq beforeKernel afterKernel grid
    (bindCorePid (beforeBaseEnv N gx) 9 10 11) (bindCorePid (afterBaseEnv N gx) 11 12 13)
    gm0 4 specB specA hB hA hsepB hsepA hw_eq

theorem universal_denote_equiv (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : FVal) :
    denoteGridOutput beforeKernel { gx := 2, gy := 1, gz := 1 }
      (bindCorePid (beforeBaseEnv 10 2) 9 10 11)
      (mkLoopAddStore
        [.f32 x0, .f32 x1, .f32 x2, .f32 x3, .f32 x4, .f32 x5, .f32 x6, .f32 x7, .f32 x8, .f32 x9]
        [.f32 y0, .f32 y1, .f32 y2, .f32 y3, .f32 y4, .f32 y5, .f32 y6, .f32 y7, .f32 y8, .f32 y9]
        10) 4
    = denoteGridOutput afterKernel { gx := 2, gy := 1, gz := 1 }
      (bindCorePid (afterBaseEnv 10 2) 11 12 13)
      (mkLoopAddStore
        [.f32 x0, .f32 x1, .f32 x2, .f32 x3, .f32 x4, .f32 x5, .f32 x6, .f32 x7, .f32 x8, .f32 x9]
        [.f32 y0, .f32 y1, .f32 y2, .f32 y3, .f32 y4, .f32 y5, .f32 y6, .f32 y7, .f32 y8, .f32 y9]
        10) 4 :=
  parametric_loop_grid_equiv 10 2 (by decide)
    [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]
    [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9]
    rfl rfl

end LinalgVerify.Proofs.FlagOSLoopAdd
