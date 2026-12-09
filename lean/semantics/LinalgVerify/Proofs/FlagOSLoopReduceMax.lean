/-
  Machine-checked Lean 4 proof for `flagos_loop_reduce_max` (Huawei Ascend MLIR Linalg IR).
  Proves both sides of the semantic gap for an `scf.for` `iter_args` + `scf.yield` reduction:
    1. `parametric_loop_finite_equiv` & `denote_finite_equiv`: on all finite rational inputs of length `4 * k`,
       `before` (`cmpf ogt + une + select`) and `after` (`arith.maxnumf`) yield `ListRel elemEquiv` outputs.
    2. `denote_nan_counterexample`: on concrete 8-element NaN input (`N = 8`), `before` propagates `.nan`
       while `after` drops `.nan` to `1.0`, violating output equivalence.
-/

import LinalgVerify.Generated.FlagOSLoopReduceMax
import LinalgVerify.DenoteLemmas

namespace LinalgVerify.Proofs.FlagOSLoopReduceMax

open LinalgVerify

local macro "env_find_hit" : tactic =>
  `(tactic| (
    try dsimp only [getInt, getIntOp]
    repeat (first
      | rw [Env.find?_set_self]
      | rw [Env.find?_set_ne _ _ (by decide)])
    try simp [MemRefView.subview1D, MemRefView.stride1D]))

local macro "env_find_hyp " h:term : tactic =>
  `(tactic| (
    try dsimp only [getInt, getIntOp]
    repeat rw [Env.find?_set_ne _ _ (by decide)]
    first | exact $h | (have h__ := $h; rw [h__]; try rfl)))

abbrev beforeKernel : KernelFunc := LinalgVerify.Generated.FlagOSLoopReduceMax.beforeKernel
abbrev afterKernel : KernelFunc := LinalgVerify.Generated.FlagOSLoopReduceMax.afterKernel

def baseEnv (N : Nat) : Env := [
  (0, .view { bufId := 0, offset := 0, sizes := [4], strides := [1] }),
  (1, .view { bufId := 1, offset := 0, sizes := [4], strides := [1] }),
  (2, .view { bufId := 2, offset := 0, sizes := [N], strides := [1] }),
  (3, .view { bufId := 3, offset := 0, sizes := [4], strides := [1] }),
  (4, .scalar (.i32 (Int.ofNat N))),
  (5, .scalar (.i32 1)),
  (6, .scalar (.i32 1)),
  (7, .scalar (.i32 1)),
  (8, .scalar (.i32 0)),
  (9, .scalar (.i32 0)),
  (10, .scalar (.i32 0))
]

def mkReduceStore (xs : List ElemVal) : BufferStore := [
  (0, List.replicate 4 (.i32 0)),
  (1, List.replicate 4 (.i32 0)),
  (2, xs),
  (3, List.replicate 4 (.f32 FVal.zero))
]

/-! ## Concrete NaN Counterexample (`N = 8`) -/

def nanReduceInput : List ElemVal :=
  [.f32 .nan, .f32 FVal.zero, .f32 FVal.zero, .f32 FVal.zero,
   .f32 FVal.one, .f32 FVal.zero, .f32 FVal.zero, .f32 FVal.zero]

theorem denote_nan_counterexample :
    GridPairCounterexampleAt beforeKernel afterKernel
      { gx := 1, gy := 1, gz := 1 } { gx := 1, gy := 1, gz := 1 }
      (bindCorePid (baseEnv 8) 8 9 10) (bindCorePid (baseEnv 8) 8 9 10)
      (mkReduceStore nanReduceInput) 3 := by
  refine ⟨[.f32 .nan, .f32 FVal.zero, .f32 FVal.zero, .f32 FVal.zero],
          [.f32 FVal.one, .f32 FVal.zero, .f32 FVal.zero, .f32 FVal.zero], ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rw [← listBeq_true_iff_listEquiv]
    decide

/-! ## Finite Rational Equivalence for `cmpf ogt + une + select` vs `maxnumf` -/

private theorem qval_beq_self (x : QVal) : QVal.beq x x = true := by
  simp [QVal.beq]

private theorem qval_mul_lt_of_equiv {a b x : QVal} (hab : QVal.equiv a b) :
    (a.num * (x.den : Int) < x.num * (a.den : Int)) ↔ (b.num * (x.den : Int) < x.num * (b.den : Int)) := by
  have hab' : a.num * (b.den : Int) = b.num * (a.den : Int) := hab
  have ha : (0 : Int) < a.den := Int.natCast_pos.mpr a.den_pos
  have hb : (0 : Int) < b.den := Int.natCast_pos.mpr b.den_pos
  constructor
  · intro hlt
    have hmul : a.num * (x.den : Int) * (b.den : Int) < x.num * (a.den : Int) * (b.den : Int) :=
      Int.mul_lt_mul_of_pos_right hlt hb
    have hl : a.num * (x.den : Int) * (b.den : Int) = b.num * (x.den : Int) * (a.den : Int) := by
      calc a.num * (x.den : Int) * (b.den : Int)
          = a.num * (b.den : Int) * (x.den : Int) := Int.mul_right_comm _ _ _
        _ = b.num * (a.den : Int) * (x.den : Int) := by rw [hab']
        _ = b.num * (x.den : Int) * (a.den : Int) := Int.mul_right_comm _ _ _
    have hr : x.num * (a.den : Int) * (b.den : Int) = x.num * (b.den : Int) * (a.den : Int) :=
      Int.mul_right_comm _ _ _
    rw [hl, hr] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt ha)
  · intro hlt
    have hmul : b.num * (x.den : Int) * (a.den : Int) < x.num * (b.den : Int) * (a.den : Int) :=
      Int.mul_lt_mul_of_pos_right hlt ha
    have hl : b.num * (x.den : Int) * (a.den : Int) = a.num * (x.den : Int) * (b.den : Int) := by
      calc b.num * (x.den : Int) * (a.den : Int)
          = b.num * (a.den : Int) * (x.den : Int) := Int.mul_right_comm _ _ _
        _ = a.num * (b.den : Int) * (x.den : Int) := by rw [← hab']
        _ = a.num * (x.den : Int) * (b.den : Int) := Int.mul_right_comm _ _ _
    have hr : x.num * (b.den : Int) * (a.den : Int) = x.num * (a.den : Int) * (b.den : Int) :=
      Int.mul_right_comm _ _ _
    rw [hl, hr] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hb)

private theorem qval_mul_gt_of_equiv {a b x : QVal} (hab : QVal.equiv a b) :
    (x.num * (a.den : Int) < a.num * (x.den : Int)) ↔ (x.num * (b.den : Int) < b.num * (x.den : Int)) := by
  have hab' : a.num * (b.den : Int) = b.num * (a.den : Int) := hab
  have ha : (0 : Int) < a.den := Int.natCast_pos.mpr a.den_pos
  have hb : (0 : Int) < b.den := Int.natCast_pos.mpr b.den_pos
  constructor
  · intro hlt
    have hmul : x.num * (a.den : Int) * (b.den : Int) < a.num * (x.den : Int) * (b.den : Int) :=
      Int.mul_lt_mul_of_pos_right hlt hb
    have hl : x.num * (a.den : Int) * (b.den : Int) = x.num * (b.den : Int) * (a.den : Int) :=
      Int.mul_right_comm _ _ _
    have hr : a.num * (x.den : Int) * (b.den : Int) = b.num * (x.den : Int) * (a.den : Int) := by
      calc a.num * (x.den : Int) * (b.den : Int)
          = a.num * (b.den : Int) * (x.den : Int) := Int.mul_right_comm _ _ _
        _ = b.num * (a.den : Int) * (x.den : Int) := by rw [hab']
        _ = b.num * (x.den : Int) * (a.den : Int) := Int.mul_right_comm _ _ _
    rw [hl, hr] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt ha)
  · intro hlt
    have hmul : x.num * (b.den : Int) * (a.den : Int) < b.num * (x.den : Int) * (a.den : Int) :=
      Int.mul_lt_mul_of_pos_right hlt ha
    have hl : x.num * (b.den : Int) * (a.den : Int) = x.num * (a.den : Int) * (b.den : Int) :=
      Int.mul_right_comm _ _ _
    have hr : b.num * (x.den : Int) * (a.den : Int) = a.num * (x.den : Int) * (b.den : Int) := by
      calc b.num * (x.den : Int) * (a.den : Int)
          = b.num * (a.den : Int) * (x.den : Int) := Int.mul_right_comm _ _ _
        _ = a.num * (b.den : Int) * (x.den : Int) := by rw [← hab']
        _ = a.num * (x.den : Int) * (b.den : Int) := Int.mul_right_comm _ _ _
    rw [hl, hr] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hb)

theorem maxSelect_equiv_maxnum_finite (x a b : QVal) (hab : QVal.equiv a b) :
    let vB := FVal.select (FVal.cmpOgt (.finite x) (.finite a) || FVal.cmpUne (.finite x) (.finite x)) (.finite x) (.finite a)
    let vA := FVal.maxnum (.finite x) (.finite b)
    ∃ rB rA : QVal, vB = .finite rB ∧ vA = .finite rA ∧ QVal.equiv rB rA := by
  dsimp only
  simp only [FVal.cmpOgt, FVal.cmpUne, qval_beq_self, Bool.not_true, Bool.or_false,
    FVal.select, FVal.maxnum, QVal.bgt, QVal.blt]
  have hlt := qval_mul_lt_of_equiv (x := x) hab
  have hgt := qval_mul_gt_of_equiv (x := x) hab
  by_cases hxa : a.num * (x.den : Int) < x.num * (a.den : Int)
  · have hxb : b.num * (x.den : Int) < x.num * (b.den : Int) := hlt.mp hxa
    have hnot : ¬(x.num * (b.den : Int) < b.num * (x.den : Int)) := by omega
    exact ⟨x, x, by simp [hxa], by simp [hnot], rfl⟩
  · have hnxb : ¬(b.num * (x.den : Int) < x.num * (b.den : Int)) := fun h => hxa (hlt.mpr h)
    by_cases hxb : x.num * (b.den : Int) < b.num * (x.den : Int)
    · exact ⟨a, b, by simp [hxa], by simp [hxb], hab⟩
    · have heq_xb : x.num * (b.den : Int) = b.num * (x.den : Int) := by omega
      have hpos_b : (0 : Int) < b.den := Int.natCast_pos.mpr b.den_pos
      have heq_mul : a.num * (x.den : Int) * (b.den : Int) = x.num * (a.den : Int) * (b.den : Int) := by
        calc a.num * (x.den : Int) * (b.den : Int)
            = a.num * (b.den : Int) * (x.den : Int) := Int.mul_right_comm _ _ _
          _ = b.num * (a.den : Int) * (x.den : Int) := by rw [hab]
          _ = b.num * (x.den : Int) * (a.den : Int) := Int.mul_right_comm _ _ _
          _ = x.num * (b.den : Int) * (a.den : Int) := by rw [← heq_xb]
          _ = x.num * (a.den : Int) * (b.den : Int) := Int.mul_right_comm _ _ _
      have heq_ax : a.num * (x.den : Int) = x.num * (a.den : Int) :=
        Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hpos_b) heq_mul
      exact ⟨a, x, by simp [hxa], by simp [hxb], heq_ax⟩

/-! ## Parametric Loop Induction for Arbitrary `N = 4 * k` -/

def loopBodyB : List Stmt :=
  match beforeKernel.body.drop 6 with
  | Stmt.scfFor _ _ _ _ _ _ b _ :: _ => b
  | _ => []

def loopBodyA : List Stmt :=
  match afterKernel.body.drop 6 with
  | Stmt.scfFor _ _ _ _ _ _ b _ :: _ => b
  | _ => []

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

private theorem denoteStmt_memrefSubview_lit4 (st : CoreState) (dst src : VarId)
    {v : MemRefView}
    (hsrc : st.env.find? src = some (.view v)) :
    denoteStmt st (.memrefSubview dst src (.lit 0) (.lit 4) 1) =
      .ok (CoreState.mk (st.env.set dst (.view (v.subview1D 0 4 1)))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hsrc ⊢
  unfold denoteStmt
  dsimp only [getView, getIntOp]
  rw [hsrc]
  rfl

private theorem bufferStore_update_cons_self (s : BufferStore) (b : BufId) (v1 v2 : List ElemVal) :
    BufferStore.update ((b, v1) :: s) b v2 = (b, v2) :: s := by
  simp [BufferStore.update]

private theorem bufferStore_find?_cons_self (s : BufferStore) (b : BufId) (v : List ElemVal) :
    BufferStore.find? ((b, v) :: s) b = some v := by
  simp [BufferStore.find?]

private theorem padTile4_len4 {vals : List ElemVal} (h : vals.length = 4) : padTile4 vals = vals := by
  simp [padTile4, h]

private theorem zipWith_maxSelect_finite (xs ys : List QVal) (hx : xs.length = 4) (hy : ys.length = 4)
    (accA : List QVal) (ha : accA.length = 4) (heq : ListRel QVal.equiv ys accA) :
    ∃ rB rA : List QVal,
      rB.length = 4 ∧ rA.length = 4 ∧ ListRel QVal.equiv rB rA ∧
      (List.zipWith (fun x y => FVal.select (FVal.cmpOgt x y || FVal.cmpUne x x) x y)
        (xs.map FVal.finite) (ys.map FVal.finite)).map ElemVal.f32 =
        rB.map (fun q => ElemVal.f32 (.finite q)) ∧
      (List.zipWith (evalTensorBin .maxnumf) (xs.map FVal.finite) (accA.map FVal.finite)).map ElemVal.f32 =
        rA.map (fun q => ElemVal.f32 (.finite q)) := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at hx
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at hy
  rcases accA with _ | ⟨z0, _ | ⟨z1, _ | ⟨z2, _ | ⟨z3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at ha
  rcases heq with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, hnil⟩⟩⟩⟩
  rcases maxSelect_equiv_maxnum_finite x0 y0 z0 h0 with ⟨b0, a0, eb0, ea0, eq0⟩
  rcases maxSelect_equiv_maxnum_finite x1 y1 z1 h1 with ⟨b1, a1, eb1, ea1, eq1⟩
  rcases maxSelect_equiv_maxnum_finite x2 y2 z2 h2 with ⟨b2, a2, eb2, ea2, eq2⟩
  rcases maxSelect_equiv_maxnum_finite x3 y3 z3 h3 with ⟨b3, a3, eb3, ea3, eq3⟩
  refine ⟨[b0, b1, b2, b3], [a0, a1, a2, a3], rfl, rfl,
    ListRel.cons eq0 (ListRel.cons eq1 (ListRel.cons eq2 (ListRel.cons eq3 ListRel.nil))), ?_, ?_⟩
  · simp [eb0, eb1, eb2, eb3]
  · simp [evalTensorBin, ea0, ea1, ea2, ea3]

def LoopReduceInv (k : Nat) (xs : List QVal) (accB accA : List QVal)
    (stB stA : CoreState) : Prop :=
  accB.length = 4 ∧ accA.length = 4 ∧ ListRel QVal.equiv accB accA ∧
  stB.env.find? 2 = some (.view { bufId := 2, offset := 0, sizes := [4 * k], strides := [1] }) ∧
  stA.env.find? 2 = some (.view { bufId := 2, offset := 0, sizes := [4 * k], strides := [1] }) ∧
  stB.env.find? 3 = some (.view { bufId := 3, offset := 0, sizes := [4], strides := [1] }) ∧
  stA.env.find? 3 = some (.view { bufId := 3, offset := 0, sizes := [4], strides := [1] }) ∧
  stB.env.find? 19 = some (.tensor { shape := [4], data := accB.map (fun q => ElemVal.f32 (.finite q)) }) ∧
  stA.env.find? 19 = some (.tensor { shape := [4], data := accA.map (fun q => ElemVal.f32 (.finite q)) }) ∧
  stB.gm.find? 2 = some (xs.map (fun q => ElemVal.f32 (.finite q))) ∧
  stA.gm.find? 2 = some (xs.map (fun q => ElemVal.f32 (.finite q))) ∧
  (∃ ob, stB.gm.find? 3 = some ob ∧ ob.length = 4) ∧
  (∃ oa, stA.gm.find? 3 = some oa ∧ oa.length = 4) ∧
  (∀ b, b < 1000 → stB.ub.find? b = none) ∧
  (∀ b, b < 1000 → stA.ub.find? b = none) ∧
  stB.writes = [] ∧ stA.writes = [] ∧
  stB.halted = false ∧ stA.halted = false

private theorem step_reduce_loop (k q : Nat) (hq : q < k) (xs accB accA : List QVal)
    (hxs : xs.length = 4 * k) (stB stA : CoreState)
    (hInv : LoopReduceInv k xs accB accA stB stA) :
    ∃ accB' accA' stB' stA',
      (let ⟨cEnv, cGm, cUb, cNxt, cR, cW, cH⟩ := stB
       match denoteStmts (CoreState.mk (cEnv.set 18 (.scalar (.idx (Int.ofNat (4 * q))))) cGm cUb cNxt cR cW cH) loopBodyB with
       | Except.error e => Except.error e
       | Except.ok ⟨bEnv, bGm, bUb, bNxt, bR, bW, bH⟩ =>
           match bEnv.find? 28 with
           | none => Except.error (VerifyError.unknownVar 28)
           | some yVal => Except.ok (CoreState.mk (bEnv.set 19 yVal) bGm bUb bNxt bR bW bH)) = Except.ok stB' ∧
      (let ⟨cEnv, cGm, cUb, cNxt, cR, cW, cH⟩ := stA
       match denoteStmts (CoreState.mk (cEnv.set 18 (.scalar (.idx (Int.ofNat (4 * q))))) cGm cUb cNxt cR cW cH) loopBodyA with
       | Except.error e => Except.error e
       | Except.ok ⟨bEnv, bGm, bUb, bNxt, bR, bW, bH⟩ =>
           match bEnv.find? 25 with
           | none => Except.error (VerifyError.unknownVar 25)
           | some yVal => Except.ok (CoreState.mk (bEnv.set 19 yVal) bGm bUb bNxt bR bW bH)) = Except.ok stA' ∧
      LoopReduceInv k xs accB' accA' stB' stA' := by
  rcases hInv with ⟨hb4, ha4, heqAcc, he2B, he2A, he3B, he3A, he19B, he19A,
    hgm2B, hgm2A, ⟨obB, hgm3B, hobB⟩, ⟨oaA, hgm3A, hoaA⟩, hubB, hubA, hwrB, hwrA, hnhB, hnhA⟩
  rcases stB with ⟨envB, gmB, ubB, nxtB, rdB, wrB, haltedB⟩
  rcases stA with ⟨envA, gmA, ubA, nxtA, rdA, wrA, haltedA⟩
  dsimp only at he2B he2A he3B he3A he19B he19A hgm2B hgm2A hgm3B hgm3A hubB hubA hwrB hwrA hnhB hnhA ⊢
  subst hwrB hwrA hnhB hnhA
  let qTile := (xs.drop (4 * q)).take 4
  have hqtlen : qTile.length = 4 := by simp [qTile, List.length_take, List.length_drop, hxs]; omega
  let fxs := xs.map FVal.finite
  let fTile := qTile.map FVal.finite
  have hfmap : xs.map (fun q => ElemVal.f32 (.finite q)) = fxs.map ElemVal.f32 := by
    simp [fxs, List.map_map]
  have hftile_eq : ((fxs.drop (4 * q)).take 4) = fTile := by
    simp [fxs, qTile, fTile, List.map_drop, List.map_take]
  have hftlen : fTile.length = 4 := by simp [fTile, hqtlen]
  have hpad_eq : padTile4 (fTile.map ElemVal.f32) = fTile.map ElemVal.f32 :=
    padTile4_len4 (by simp [hftlen])
  have hmapB : accB.map (fun q => ElemVal.f32 (.finite q)) = (accB.map FVal.finite).map ElemVal.f32 := by
    simp [List.map_map]
  have hmapA : accA.map (fun q => ElemVal.f32 (.finite q)) = (accA.map FVal.finite).map ElemVal.f32 := by
    simp [List.map_map]
  rw [hfmap] at hgm2B hgm2A
  rw [hmapB] at he19B
  rw [hmapA] at he19A
  rcases zipWith_maxSelect_finite qTile accB hqtlen hb4 accA ha4 heqAcc with
    ⟨rB, rA, hrB4, hrA4, heqR, hresB, hresA⟩
  let envB' : Env :=
    ((((((((((envB.set 18 (.scalar (.idx (Int.ofNat (4 * q))))).set 20 (.view { bufId := 2, offset := Int.ofNat (4 * q), sizes := [4], strides := [1] })).set
        21 (.view { bufId := 1000 + nxtB, offset := 0, sizes := [4], strides := [1] })).set
        22 (.view (({ bufId := 2, offset := Int.ofNat (4 * q), sizes := [4], strides := [1] } : MemRefView).subview1D 0 4 1))).set
        23 (.view (({ bufId := 1000 + nxtB, offset := 0, sizes := [4], strides := [1] } : MemRefView).subview1D 0 4 1))).set
        24 (.tensor { shape := [4], data := fTile.map ElemVal.f32 })).set
        25 (.boolTensor (List.zipWith (fun x y => some (FVal.cmpOgt x y)) fTile (accB.map FVal.finite)))).set
        26 (.boolTensor (fTile.map (fun x => some (FVal.cmpUne x x))))).set
        27 (.boolTensor (List.zipWith optBoolOr
          (List.zipWith (fun x y => some (FVal.cmpOgt x y)) fTile (accB.map FVal.finite))
          (fTile.map (fun x => some (FVal.cmpUne x x)))))).set
        28 (.tensor { shape := [4], data := rB.map (fun q => ElemVal.f32 (.finite q)) }))
  have hbodyB :
      denoteStmts (CoreState.mk (envB.set 18 (.scalar (.idx (Int.ofNat (4 * q))))) gmB ubB nxtB rdB [] false) loopBodyB =
      .ok (CoreState.mk envB'
          gmB ((1000 + nxtB, fTile.map ElemVal.f32) :: ubB) (nxtB + 1)
          (rdB ++ ({ bufId := 2, offset := Int.ofNat (4 * q), sizes := [4], strides := [1] } : MemRefView).addrs1D) [] false) := by
    dsimp only [loopBodyB, beforeKernel, LinalgVerify.Generated.FlagOSLoopReduceMax.beforeKernel, List.drop]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefReinterpretCast_of _ 20 2 (.var 18) 4 (.lit 1)
      (by env_find_hyp he2B)
      (by env_find_hit) rfl)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefAlloc_of _ 21 4 true)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_lit4 _ 22 20 (by env_find_hit))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_lit4 _ 23 21 (by env_find_hit))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefCopy_gm_to_ub4_pad _ 22 23 (4 * q) 4
      (by env_find_hit)
      (by env_find_hit)
      (ub_find?_lt_1000_of_cons nxtB _ ubB hubB 2 (by decide)) hgm2B
      (bufferStore_find?_cons_self ubB (1000 + nxtB) _) (by simp [fxs, hxs]; omega) (by decide))]
    dsimp only
    rw [bufferStore_update_cons_self, hftile_eq, hpad_eq]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 24 21
      (by env_find_hit)
      (bufferStore_find?_cons_self ubB (1000 + nxtB) _) (by simp [hftlen]))]
    rw [denoteStmts_maxSelect_ub4 _ 25 26 27 28 24 19 []
      (by env_find_hit)
      (by env_find_hyp he19B)
      hftlen (by simp [hb4]) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [denoteStmts_nil]
    dsimp only [fTile] at hresB ⊢
    rw [hresB]
  let envA' : Env :=
    (((((((envA.set 18 (.scalar (.idx (Int.ofNat (4 * q))))).set 20 (.view { bufId := 2, offset := Int.ofNat (4 * q), sizes := [4], strides := [1] })).set
        21 (.view { bufId := 1000 + nxtA, offset := 0, sizes := [4], strides := [1] })).set
        22 (.view (({ bufId := 2, offset := Int.ofNat (4 * q), sizes := [4], strides := [1] } : MemRefView).subview1D 0 4 1))).set
        23 (.view (({ bufId := 1000 + nxtA, offset := 0, sizes := [4], strides := [1] } : MemRefView).subview1D 0 4 1))).set
        24 (.tensor { shape := [4], data := fTile.map ElemVal.f32 })).set
        25 (.tensor { shape := [4], data := rA.map (fun q => ElemVal.f32 (.finite q)) }))
  have hbodyA :
      denoteStmts (CoreState.mk (envA.set 18 (.scalar (.idx (Int.ofNat (4 * q))))) gmA ubA nxtA rdA [] false) loopBodyA =
      .ok (CoreState.mk envA'
          gmA ((1000 + nxtA, fTile.map ElemVal.f32) :: ubA) (nxtA + 1)
          (rdA ++ ({ bufId := 2, offset := Int.ofNat (4 * q), sizes := [4], strides := [1] } : MemRefView).addrs1D) [] false) := by
    dsimp only [loopBodyA, afterKernel, LinalgVerify.Generated.FlagOSLoopReduceMax.afterKernel, List.drop]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefReinterpretCast_of _ 20 2 (.var 18) 4 (.lit 1)
      (by env_find_hyp he2A)
      (by env_find_hit) rfl)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefAlloc_of _ 21 4 true)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_lit4 _ 22 20 (by env_find_hit))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_lit4 _ 23 21 (by env_find_hit))]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefCopy_gm_to_ub4_pad _ 22 23 (4 * q) 4
      (by env_find_hit)
      (by env_find_hit)
      (ub_find?_lt_1000_of_cons nxtA _ ubA hubA 2 (by decide)) hgm2A
      (bufferStore_find?_cons_self ubA (1000 + nxtA) _) (by simp [fxs, hxs]; omega) (by decide))]
    dsimp only
    rw [bufferStore_update_cons_self, hftile_eq, hpad_eq]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_bufToTensor_ub4 _ 24 21
      (by env_find_hit)
      (bufferStore_find?_cons_self ubA (1000 + nxtA) _) (by simp [hftlen]))]
    rw [denoteStmts_singleton_false _ _ _ rfl (denoteStmt_tensorBin_ub4 _ 25 .maxnumf 24 19
      (by env_find_hit)
      (by env_find_hyp he19A)
      hftlen (by simp [ha4]))]
    dsimp only [fTile] at hresA ⊢
    rw [hresA]
  let stBOut := CoreState.mk (envB'.set 19 (.tensor { shape := [4], data := rB.map (fun q => ElemVal.f32 (.finite q)) }))
    gmB ((1000 + nxtB, fTile.map ElemVal.f32) :: ubB) (nxtB + 1)
    (rdB ++ ({ bufId := 2, offset := Int.ofNat (4 * q), sizes := [4], strides := [1] } : MemRefView).addrs1D) [] false
  let stAOut := CoreState.mk (envA'.set 19 (.tensor { shape := [4], data := rA.map (fun q => ElemVal.f32 (.finite q)) }))
    gmA ((1000 + nxtA, fTile.map ElemVal.f32) :: ubA) (nxtA + 1)
    (rdA ++ ({ bufId := 2, offset := Int.ofNat (4 * q), sizes := [4], strides := [1] } : MemRefView).addrs1D) [] false
  refine ⟨rB, rA, stBOut, stAOut, ?_, ?_, hrB4, hrA4, heqR, ?_, ?_, ?_, ?_, Env.find?_set_self _ _ _, Env.find?_set_self _ _ _, ?_, ?_,
    ⟨obB, hgm3B, hobB⟩, ⟨oaA, hgm3A, hoaA⟩,
    ub_find?_lt_1000_of_cons nxtB _ ubB hubB,
    ub_find?_lt_1000_of_cons nxtA _ ubA hubA,
    rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [hbodyB]
    dsimp only
    rw [Env.find?_set_self]
  · dsimp only
    rw [hbodyA]
    dsimp only
    rw [Env.find?_set_self]
  · env_find_hyp he2B
  · env_find_hyp he2A
  · env_find_hyp he3B
  · env_find_hyp he3A
  · rw [hfmap]; exact hgm2B
  · rw [hfmap]; exact hgm2A

private theorem recordViewWrites_listRel_equiv_max (v : MemRefView) (ws1 ws2 : List (Addr × ElemVal))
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

private theorem listRel_equiv_at (a b : List QVal) (hab : ListRel QVal.equiv a b)
    (i : Nat) (ha : i < a.length) (hb : i < b.length) :
    ∃ u1 u2,
      (a.map (fun q => ElemVal.f32 (.finite q)))[i]? = some u1 ∧
      (b.map (fun q => ElemVal.f32 (.finite q)))[i]? = some u2 ∧
      elemEquiv u1 u2 := by
  induction hab generalizing i with
  | nil => simp at ha
  | @cons x y r1 r2 hxy hrest ih =>
      cases i with
      | zero => exact ⟨.f32 (.finite x), .f32 (.finite y), rfl, rfl, hxy⟩
      | succ i' =>
          simp only [List.length_cons] at ha hb
          exact ih i' (by omega) (by omega)

private theorem listRel_equiv_f32_finite (a b : List QVal) (hab : ListRel QVal.equiv a b) :
    ListRel elemEquiv (a.map (fun q => ElemVal.f32 (.finite q))) (b.map (fun q => ElemVal.f32 (.finite q))) := by
  induction hab with
  | nil => exact ListRel.nil
  | cons hx _ ih => exact ListRel.cons hx ih

theorem parametric_loop_finite_equiv (k : Nat) (xs : List QVal) (hxs : xs.length = 4 * k) :
    GridPairEquivAt beforeKernel afterKernel
      { gx := 1, gy := 1, gz := 1 } { gx := 1, gy := 1, gz := 1 }
      (bindCorePid (baseEnv (4 * k)) 8 9 10) (bindCorePid (baseEnv (4 * k)) 8 9 10)
      (mkReduceStore (xs.map (fun q => ElemVal.f32 (.finite q)))) 3 := by
  let gm0 := mkReduceStore (xs.map (fun q => ElemVal.f32 (.finite q)))
  let grid : GridDim := { gx := 1, gy := 1, gz := 1 }
  let env0 := bindCorePid (baseEnv (4 * k)) 8 9 10 { px := 0, py := 0, pz := 0 }
  let initSt := CoreState.mk env0 gm0 [] 0 [] [] false
  have hpreB : denoteStmts initSt (beforeKernel.body.take 6) =
      denoteStmts initSt (afterKernel.body.take 6) := rfl
  let neg1000 : QVal := { num := -1000, den := 1 }
  let st0 := CoreState.mk
    ([ (16, .scalar (.idx (Int.ofNat (4 * k)))),
       (15, .tensor { shape := [4], data := List.replicate 4 (.f32 (.finite neg1000)) }),
       (14, .tensor { shape := [4], data := List.replicate 4 ElemVal.undef }),
       (13, .scalar (.f32 (.finite neg1000))),
       (12, .scalar (.idx 4)),
       (11, .scalar (.idx 0)) ] ++ env0)
    gm0 [] 0 [] [] false
  have hpre_eq : denoteStmts initSt (beforeKernel.body.take 6) = .ok st0 := rfl
  let stepOnceB := fun (cur : CoreState) (curIv : Int) =>
    let ⟨cEnv, cGm, cUb, cNxt, cR, cW, cH⟩ := cur
    match denoteStmts (CoreState.mk (cEnv.set 18 (.scalar (.idx curIv))) cGm cUb cNxt cR cW cH) loopBodyB with
    | Except.error e => Except.error e
    | Except.ok ⟨bEnv, bGm, bUb, bNxt, bR, bW, bH⟩ =>
        match bEnv.find? 28 with
        | none => Except.error (VerifyError.unknownVar 28)
        | some yVal => Except.ok (CoreState.mk (bEnv.set 19 yVal) bGm bUb bNxt bR bW bH)
  let stepOnceA := fun (cur : CoreState) (curIv : Int) =>
    let ⟨cEnv, cGm, cUb, cNxt, cR, cW, cH⟩ := cur
    match denoteStmts (CoreState.mk (cEnv.set 18 (.scalar (.idx curIv))) cGm cUb cNxt cR cW cH) loopBodyA with
    | Except.error e => Except.error e
    | Except.ok ⟨bEnv, bGm, bUb, bNxt, bR, bW, bH⟩ =>
        match bEnv.find? 25 with
        | none => Except.error (VerifyError.unknownVar 25)
        | some yVal => Except.ok (CoreState.mk (bEnv.set 19 yVal) bGm bUb bNxt bR bW bH)
  have hrun_ind : ∀ m q accB accA stB stA,
      q + m ≤ k →
      LoopReduceInv k xs accB accA stB stA →
      ∃ accB' accA' stB' stA',
        runForTrips stepOnceB (Int.ofNat (4 * q)) 4 m stB = .ok stB' ∧
        runForTrips stepOnceA (Int.ofNat (4 * q)) 4 m stA = .ok stA' ∧
        LoopReduceInv k xs accB' accA' stB' stA' := by
    intro m
    induction m with
    | zero =>
        intro q accB accA stB stA _ hInv
        exact ⟨accB, accA, stB, stA, rfl, rfl, hInv⟩
    | succ m' ih =>
        intro q accB accA stB stA hle hInv
        rcases step_reduce_loop k q (by omega) xs accB accA hxs stB stA hInv with
          ⟨accB1, accA1, stB1, stA1, okB1, okA1, hInv1⟩
        have hiv : Int.ofNat (4 * q) + 4 = Int.ofNat (4 * (q + 1)) := by
          change ((4 * q : Nat) : Int) + 4 = ((4 * (q + 1) : Nat) : Int); omega
        rcases ih (q + 1) accB1 accA1 stB1 stA1 (by omega) hInv1 with
          ⟨accBf, accAf, stBf, stAf, okBf, okAf, hInvf⟩
        have hnhB := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hnhA := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨accBf, accAf, stBf, stAf, ?_, ?_, hInvf⟩
        · unfold runForTrips
          simp only [hnhB, Bool.false_eq_true, ↓reduceIte, stepOnceB, okB1, hiv]
          exact okBf
        · unfold runForTrips
          simp only [hnhA, Bool.false_eq_true, ↓reduceIte, stepOnceA, okA1, hiv]
          exact okAf
  let stLoop0 := CoreState.mk (st0.env.set 19 (.tensor { shape := [4], data := List.replicate 4 (.f32 (.finite neg1000)) }))
    gm0 [] 0 [] [] false
  have hInv0 : LoopReduceInv k xs (List.replicate 4 neg1000) (List.replicate 4 neg1000) stLoop0 stLoop0 := by
    refine ⟨rfl, rfl, ListRel.cons rfl (ListRel.cons rfl (ListRel.cons rfl (ListRel.cons rfl ListRel.nil))),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨List.replicate 4 (.f32 FVal.zero), rfl, rfl⟩,
      ⟨List.replicate 4 (.f32 FVal.zero), rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  rcases hrun_ind k 0 (List.replicate 4 neg1000) (List.replicate 4 neg1000) stLoop0 stLoop0 (by omega) hInv0 with
    ⟨accBf, accAf, stBf, stAf, okLoopB, okLoopA, hInvf⟩
  rcases hInvf with ⟨hb4, ha4, heqAcc, _, _, he3B, he3A, he19B, he19A, _, _,
    ⟨obB, hgm3B, hobB⟩, ⟨oaA, hgm3A, hoaA⟩, hubB, hubA, hwrB, hwrA, hnhB, hnhA⟩
  have hsplitB : beforeKernel.body = beforeKernel.body.take 6 ++
      (.scfFor (some 17) 18 (.var 11) (.var 16) (.var 12) (some (19, 15)) loopBodyB (some 28) :: beforeKernel.body.drop 7) := by
    unfold loopBodyB; rfl
  have hsplitA : afterKernel.body = afterKernel.body.take 6 ++
      (.scfFor (some 17) 18 (.var 11) (.var 16) (.var 12) (some (19, 15)) loopBodyA (some 25) :: afterKernel.body.drop 7) := by
    unfold loopBodyA; rfl
  let effB : CoreEffect := { coreIdx := 0, reads := stBf.reads, writes := recordViewWrites { bufId := 3, offset := 0, sizes := [4], strides := [1] } (accBf.map (fun q => ElemVal.f32 (.finite q))) stBf.writes }
  let effA : CoreEffect := { coreIdx := 0, reads := stAf.reads, writes := recordViewWrites { bufId := 3, offset := 0, sizes := [4], strides := [1] } (accAf.map (fun q => ElemVal.f32 (.finite q))) stAf.writes }
  have hcoreB : denoteCore beforeKernel 0 env0 gm0 = .ok effB := by
    unfold denoteCore
    change (match denoteStmts initSt beforeKernel.body with | Except.error e => Except.error e | Except.ok ⟨_, _, _, _, rd, wr, _⟩ => Except.ok ({ coreIdx := 0, reads := rd, writes := wr } : CoreEffect)) = _
    rw [hsplitB, denoteStmts_append, hpre_eq]
    dsimp only
    have hfor : denoteStmt st0 (.scfFor (some 17) 18 (.var 11) (.var 16) (.var 12) (some (19, 15)) loopBodyB (some 28)) =
        .ok (CoreState.mk (stBf.env.set 17 (.tensor { shape := [4], data := accBf.map (fun q => ElemVal.f32 (.finite q)) })) stBf.gm stBf.ub stBf.nextAllocId stBf.reads stBf.writes stBf.halted) := by
      unfold denoteStmt
      dsimp only
      rw [show getIntOp st0.env (.var 11) = .ok 0 from rfl]
      rw [show getIntOp st0.env (.var 16) = .ok (Int.ofNat (4 * k)) from rfl]
      rw [show getIntOp st0.env (.var 12) = .ok 4 from rfl]
      dsimp only
      rw [if_neg (by decide : ¬(4 : Int) ≤ 0)]
      rw [show st0.env.find? 15 = some (.tensor { shape := [4], data := List.replicate 4 (.f32 (.finite neg1000)) }) from rfl]
      dsimp only
      rw [scfForTrips_zero_mul4 k]
      change (match runForTrips stepOnceB (Int.ofNat (4 * 0)) 4 k stLoop0 with | Except.error e => Except.error e | Except.ok ⟨fEnv, fGm, fUb, fNxt, fR, fW, fH⟩ => match fEnv.find? 19 with | none => Except.error (VerifyError.unknownVar 19) | some finalAcc => Except.ok (CoreState.mk (fEnv.set 17 finalAcc) fGm fUb fNxt fR fW fH)) = _
      rw [okLoopB]
      dsimp only
      rw [he19B]
    rw [denoteStmts_cons_false _ _ _ _ rfl hfor, hnhB]
    dsimp only [beforeKernel, LinalgVerify.Generated.FlagOSLoopReduceMax.beforeKernel, List.drop]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefReinterpretCast_of _ 29 3 (.lit 0) 4 (.lit 1) (by env_find_hyp he3B) rfl rfl)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_lit4 _ 30 29 (Env.find?_set_self _ _ _))]
    dsimp only
    have hdefB : MemRefView.checkNoUndef "bufferization.materialize_in_destination"
        { bufId := 3, offset := 0, sizes := [4], strides := [1] } (accBf.map (fun q => ElemVal.f32 (.finite q))) = .ok () := by
      rw [show accBf.map (fun q => ElemVal.f32 (.finite q)) = (accBf.map FVal.finite).map ElemVal.f32 by simp [List.map_map]]
      apply checkNoUndef_map_f32
    rcases denoteStmt_bufMaterialize_global
        (CoreState.mk
          (((stBf.env.set 17 (.tensor { shape := [4], data := accBf.map (fun q => ElemVal.f32 (.finite q)) })).set
              29 (.view { bufId := 3, offset := 0, sizes := [4], strides := [1] })).set
              30 (.view (({ bufId := 3, offset := 0, sizes := [4], strides := [1] } : MemRefView).subview1D 0 4 1)))
          stBf.gm stBf.ub stBf.nextAllocId stBf.reads stBf.writes false)
        17 30 0 4 (accBf.map (fun q => ElemVal.f32 (.finite q)))
        (by env_find_hit)
        (by env_find_hit)
        (hubB 3 (by decide)) hgm3B (by rw [List.length_map, hb4]) (by omega) hdefB with ⟨gmF, obF, hmatB, _, _, _⟩
    rw [denoteStmts_cons_false _ _ _ _ rfl hmatB, denoteStmts_cons_false _ _ _ _ rfl rfl, denoteStmts_nil]
    rfl
  have hcoreA : denoteCore afterKernel 0 env0 gm0 = .ok effA := by
    unfold denoteCore
    change (match denoteStmts initSt afterKernel.body with | Except.error e => Except.error e | Except.ok ⟨_, _, _, _, rd, wr, _⟩ => Except.ok ({ coreIdx := 0, reads := rd, writes := wr } : CoreEffect)) = _
    rw [hsplitA, denoteStmts_append, ← hpreB, hpre_eq]
    dsimp only
    have hfor : denoteStmt st0 (.scfFor (some 17) 18 (.var 11) (.var 16) (.var 12) (some (19, 15)) loopBodyA (some 25)) =
        .ok (CoreState.mk (stAf.env.set 17 (.tensor { shape := [4], data := accAf.map (fun q => ElemVal.f32 (.finite q)) })) stAf.gm stAf.ub stAf.nextAllocId stAf.reads stAf.writes stAf.halted) := by
      unfold denoteStmt
      dsimp only
      rw [show getIntOp st0.env (.var 11) = .ok 0 from rfl]
      rw [show getIntOp st0.env (.var 16) = .ok (Int.ofNat (4 * k)) from rfl]
      rw [show getIntOp st0.env (.var 12) = .ok 4 from rfl]
      dsimp only
      rw [if_neg (by decide : ¬(4 : Int) ≤ 0)]
      rw [show st0.env.find? 15 = some (.tensor { shape := [4], data := List.replicate 4 (.f32 (.finite neg1000)) }) from rfl]
      dsimp only
      rw [scfForTrips_zero_mul4 k]
      change (match runForTrips stepOnceA (Int.ofNat (4 * 0)) 4 k stLoop0 with | Except.error e => Except.error e | Except.ok ⟨fEnv, fGm, fUb, fNxt, fR, fW, fH⟩ => match fEnv.find? 19 with | none => Except.error (VerifyError.unknownVar 19) | some finalAcc => Except.ok (CoreState.mk (fEnv.set 17 finalAcc) fGm fUb fNxt fR fW fH)) = _
      rw [okLoopA]
      dsimp only
      rw [he19A]
    rw [denoteStmts_cons_false _ _ _ _ rfl hfor, hnhA]
    dsimp only [afterKernel, LinalgVerify.Generated.FlagOSLoopReduceMax.afterKernel, List.drop]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefReinterpretCast_of _ 26 3 (.lit 0) 4 (.lit 1) (by env_find_hyp he3A) rfl rfl)]
    rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_memrefSubview_lit4 _ 27 26 (Env.find?_set_self _ _ _))]
    dsimp only
    have hdefA : MemRefView.checkNoUndef "bufferization.materialize_in_destination"
        { bufId := 3, offset := 0, sizes := [4], strides := [1] } (accAf.map (fun q => ElemVal.f32 (.finite q))) = .ok () := by
      rw [show accAf.map (fun q => ElemVal.f32 (.finite q)) = (accAf.map FVal.finite).map ElemVal.f32 by simp [List.map_map]]
      apply checkNoUndef_map_f32
    rcases denoteStmt_bufMaterialize_global
        (CoreState.mk
          (((stAf.env.set 17 (.tensor { shape := [4], data := accAf.map (fun q => ElemVal.f32 (.finite q)) })).set
              26 (.view { bufId := 3, offset := 0, sizes := [4], strides := [1] })).set
              27 (.view (({ bufId := 3, offset := 0, sizes := [4], strides := [1] } : MemRefView).subview1D 0 4 1)))
          stAf.gm stAf.ub stAf.nextAllocId stAf.reads stAf.writes false)
        17 27 0 4 (accAf.map (fun q => ElemVal.f32 (.finite q)))
        (by env_find_hit)
        (by env_find_hit)
        (hubA 3 (by decide)) hgm3A (by rw [List.length_map, ha4]) (by omega) hdefA with ⟨gmF, obF, hmatA, _, _, _⟩
    rw [denoteStmts_cons_false _ _ _ _ rfl hmatA, denoteStmts_cons_false _ _ _ _ rfl rfl, denoteStmts_nil]
    rfl
  have hB : ∀ c ∈ grid.allCores, denoteCore beforeKernel (grid.linearId c) (bindCorePid (baseEnv (4 * k)) 8 9 10 c) gm0 = .ok ((fun _ => effB) c) := by
    intro c hc
    have hce : c = { px := 0, py := 0, pz := 0 } := by
      simp [grid, GridDim.allCores_1d] at hc; exact hc
    subst hce
    exact hcoreB
  have hA : ∀ c ∈ grid.allCores, denoteCore afterKernel (grid.linearId c) (bindCorePid (baseEnv (4 * k)) 8 9 10 c) gm0 = .ok ((fun _ => effA) c) := by
    intro c hc
    have hce : c = { px := 0, py := 0, pz := 0 } := by
      simp [grid, GridDim.allCores_1d] at hc; exact hc
    subst hce
    exact hcoreA
  have hsepB : separated (grid.allCores.map (fun _ => effB)) = true := by
    simp [grid, GridDim.allCores_1d, separated, findConflict, findConflictWith]
  have hsepA : separated (grid.allCores.map (fun _ => effA)) = true := by
    simp [grid, GridDim.allCores_1d, separated, findConflict, findConflictWith]
  have hw_eq : ∀ c ∈ grid.allCores,
      ListRel (fun w1 w2 => w1.1 = w2.1 ∧ elemEquiv w1.2 w2.2) effB.writes effA.writes := by
    intro _ _
    dsimp only [effB, effA, recordViewWrites]
    rw [hwrB, hwrA]
    refine recordViewWrites_listRel_equiv_max _ [] [] _ _ ListRel.nil
      (by simp [MemRefView.size1D, hb4]) (by simp [MemRefView.size1D, ha4]) ?_
    intro i hi
    simp only [MemRefView.size1D] at hi
    exact listRel_equiv_at accBf accAf heqAcc i (by simp [hb4]; exact hi) (by simp [ha4]; exact hi)
  exact denoteGridOutput_equiv_of_core_writes_equiv beforeKernel afterKernel grid
    (bindCorePid (baseEnv (4 * k)) 8 9 10) (bindCorePid (baseEnv (4 * k)) 8 9 10)
    gm0 3 (initBuf := List.replicate 4 (.f32 FVal.zero)) rfl
    (fun _ => effB) (fun _ => effA) hB hA hsepB hsepA hw_eq

theorem denote_finite_equiv (q0 q1 q2 q3 q4 q5 q6 q7 : QVal) :
    GridPairEquivAt beforeKernel afterKernel
      { gx := 1, gy := 1, gz := 1 } { gx := 1, gy := 1, gz := 1 }
      (bindCorePid (baseEnv 8) 8 9 10) (bindCorePid (baseEnv 8) 8 9 10)
      (mkReduceStore [.f32 (.finite q0), .f32 (.finite q1), .f32 (.finite q2), .f32 (.finite q3),
                      .f32 (.finite q4), .f32 (.finite q5), .f32 (.finite q6), .f32 (.finite q7)]) 3 :=
  parametric_loop_finite_equiv 2 [q0, q1, q2, q3, q4, q5, q6, q7] rfl

end LinalgVerify.Proofs.FlagOSLoopReduceMax
