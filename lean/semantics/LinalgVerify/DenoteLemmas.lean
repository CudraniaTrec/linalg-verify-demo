/-
  Universal meta-theorems over `LinalgVerify.Denotational`:
  Proves constructively (zero custom postulates, zero Mathlib) that whenever per-core global
  footprints satisfy `separated`, concurrent multi-core `mergeEffects` is invariant under
  arbitrary core-execution interleaving permutations (`List.Perm`).
-/

import LinalgVerify.Denotational

namespace LinalgVerify

namespace BufferStore

theorem setAt_comm (xs : List ElemVal) (i j : Nat) (u v : ElemVal) (hij : i ≠ j) :
    setAt (setAt xs i u) j v = setAt (setAt xs j v) i u := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
      cases i with
      | zero =>
          cases j with
          | zero => contradiction
          | succ j' => rfl
      | succ i' =>
          cases j with
          | zero => rfl
          | succ j' =>
              have h' : i' ≠ j' := fun h => hij (congrArg Nat.succ h)
              simp [setAt, ih i' j' h']

theorem find?_update_self (s : BufferStore) (b : BufId) (vals : List ElemVal) :
    (s.update b vals).find? b = some vals := by
  induction s with
  | nil => simp [update, find?]
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      by_cases hk : k == b
      · simp [update, find?, hk]
      · simp [update, find?, hk, ih]

theorem find?_update_ne (s : BufferStore) (b1 b2 : BufId) (vals : List ElemVal) (h : b1 ≠ b2) :
    (s.update b1 vals).find? b2 = s.find? b2 := by
  induction s with
  | nil =>
      have hb : (b1 == b2) = false := beq_false_of_ne h
      simp [update, find?, hb]
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      by_cases hk1 : k == b1
      · have hk1' : k = b1 := eq_of_beq hk1
        have hk2 : (k == b2) = false := beq_false_of_ne (hk1' ▸ h)
        simp [update, find?, hk1, hk2]
      · by_cases hk2 : k == b2
        · simp [update, find?, hk1, hk2]
        · simp [update, find?, hk1, hk2, ih]

theorem update_idem (s : BufferStore) (b : BufId) (x y : List ElemVal) :
    (s.update b x).update b y = s.update b y := by
  induction s with
  | nil => simp [update]
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      by_cases hk : k == b <;> simp [update, hk, ih]

theorem update_comm_of_found (s : BufferStore) (b1 b2 : BufId) (v1 v2 : List ElemVal)
    (h : b1 ≠ b2) (hf1 : (s.find? b1).isSome) (hf2 : (s.find? b2).isSome) :
    (s.update b1 v1).update b2 v2 = (s.update b2 v2).update b1 v1 := by
  induction s with
  | nil => simp [find?] at hf1
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      by_cases hk1 : k == b1
      · have hk1' : k = b1 := eq_of_beq hk1
        have hk2 : (k == b2) = false := beq_false_of_ne (hk1' ▸ h)
        simp [update, hk1, hk2]
      · by_cases hk2 : k == b2
        · simp [update, hk1, hk2]
        · have hf1' : (find? tl b1).isSome := by simpa [find?, hk1] using hf1
          have hf2' : (find? tl b2).isSome := by simpa [find?, hk2] using hf2
          simp [update, hk1, hk2, ih hf1' hf2']

end BufferStore

theorem applyWrite_comm (s : BufferStore) (a1 a2 : Addr) (v1 v2 : ElemVal) (hne : a1 ≠ a2) :
    applyWrite (applyWrite s (a1, v1)) (a2, v2) =
    applyWrite (applyWrite s (a2, v2)) (a1, v1) := by
  rcases a1 with ⟨b1, i1⟩
  rcases a2 with ⟨b2, i2⟩
  by_cases hb : b1 = b2
  · subst hb
    have hi : i1 ≠ i2 := fun h => hne (by subst h; rfl)
    cases hfind : s.find? b1 with
    | none =>
        simp [applyWrite, hfind]
    | some buf =>
        simp [applyWrite, hfind, BufferStore.find?_update_self, BufferStore.update_idem,
          BufferStore.setAt_comm buf i1 i2 v1 v2 hi]
  · cases h1 : s.find? b1 <;> cases h2 : s.find? b2
    · simp [applyWrite, h1, h2]
    · simp [applyWrite, h1, h2, BufferStore.find?_update_ne _ _ _ _ (Ne.symm hb)]
    · simp [applyWrite, h1, h2, BufferStore.find?_update_ne _ _ _ _ hb]
    · simp [applyWrite, h1, h2,
        BufferStore.find?_update_ne _ _ _ _ hb,
        BufferStore.find?_update_ne _ _ _ _ (Ne.symm hb)]
      exact BufferStore.update_comm_of_found s b1 b2 _ _ hb (by simp [h1]) (by simp [h2])

theorem foldl_applyWrite_comm (ws : List (Addr × ElemVal)) (s : BufferStore) (w : Addr × ElemVal)
    (hdisj : ∀ w' ∈ ws, w.1 ≠ w'.1) :
    ws.foldl applyWrite (applyWrite s w) = applyWrite (ws.foldl applyWrite s) w := by
  induction ws generalizing s with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.foldl]
      have hne : w.1 ≠ hd.1 := hdisj hd List.mem_cons_self
      rw [applyWrite_comm s w.1 hd.1 w.2 hd.2 hne]
      exact ih (applyWrite s hd) (fun w' hw' => hdisj w' (List.mem_cons_of_mem hd hw'))

theorem foldl_applyWrite_disjoint_comm (ws1 ws2 : List (Addr × ElemVal)) (s : BufferStore)
    (hdisj : ∀ w1 ∈ ws1, ∀ w2 ∈ ws2, w1.1 ≠ w2.1) :
    ws2.foldl applyWrite (ws1.foldl applyWrite s) =
    ws1.foldl applyWrite (ws2.foldl applyWrite s) := by
  induction ws1 generalizing s with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.foldl]
      have hhd : ∀ w2 ∈ ws2, hd.1 ≠ w2.1 :=
        fun w2 hw2 => hdisj hd List.mem_cons_self w2 hw2
      have htl : ∀ w1 ∈ tl, ∀ w2 ∈ ws2, w1.1 ≠ w2.1 :=
        fun w1 hw1 w2 hw2 => hdisj w1 (List.mem_cons_of_mem hd hw1) w2 hw2
      rw [ih (applyWrite s hd) htl]
      rw [foldl_applyWrite_comm ws2 s hd hhd]

def WriteDisjoint (e1 e2 : CoreEffect) : Prop :=
  ∀ a ∈ e1.writeAddrs, a ∉ e2.writeAddrs

theorem WriteDisjoint.symm {e1 e2 : CoreEffect} (h : WriteDisjoint e1 e2) :
    WriteDisjoint e2 e1 :=
  fun a ha2 ha1 => h a ha1 ha2

theorem applyCoreEffect_comm (s : BufferStore) (e1 e2 : CoreEffect) (h : WriteDisjoint e1 e2) :
    applyCoreEffect (applyCoreEffect s e1) e2 =
    applyCoreEffect (applyCoreEffect s e2) e1 := by
  unfold applyCoreEffect
  apply foldl_applyWrite_disjoint_comm
  intro w1 hw1 w2 hw2 heq
  have ha1 : w1.1 ∈ e1.writeAddrs := List.mem_map.mpr ⟨w1, hw1, rfl⟩
  have ha2 : w2.1 ∈ e2.writeAddrs := List.mem_map.mpr ⟨w2, hw2, rfl⟩
  rw [← heq] at ha2
  exact h w1.1 ha1 ha2

abbrev PairwiseWriteDisjoint (effects : List CoreEffect) : Prop :=
  List.Pairwise WriteDisjoint effects

theorem foldl_applyCoreEffect_perm {gm0 : BufferStore} {es1 es2 : List CoreEffect}
    (hperm : es1.Perm es2) (hpw : PairwiseWriteDisjoint es1) :
    mergeEffects gm0 es1 = mergeEffects gm0 es2 := by
  unfold mergeEffects
  induction hperm generalizing gm0 with
  | nil => rfl
  | @cons x l1 l2 h ih =>
      simp only [List.foldl]
      exact ih hpw.of_cons
  | @swap x y l =>
      simp only [List.foldl]
      have hxy : WriteDisjoint y x := by
        cases hpw with
        | cons hhead _ => exact hhead x List.mem_cons_self
      rw [applyCoreEffect_comm gm0 y x hxy]
  | @trans l1 l2 l3 h12 h23 ih12 ih23 =>
      have hpw2 : PairwiseWriteDisjoint l2 :=
        hpw.perm h12 (fun h => h.symm)
      exact Eq.trans (ih12 hpw) (ih23 hpw2)

private theorem findAddrOverlap_none_iff (xs ys : List Addr) :
    findAddrOverlap xs ys = none ↔ ∀ x ∈ xs, x ∉ ys := by
  induction xs with
  | nil => simp [findAddrOverlap]
  | cons x xs ih =>
      simp only [findAddrOverlap]
      by_cases hmem : x ∈ ys
      · simp [hmem]
      · simp [hmem, ih]

theorem pairConflict_isNone_implies_writeDisjoint {e1 e2 : CoreEffect}
    (h : (pairConflict e1 e2).isNone = true) : WriteDisjoint e1 e2 := by
  unfold pairConflict at h
  cases ho : findAddrOverlap e1.writeAddrs e2.writeAddrs with
  | some a =>
      simp [ho] at h
  | none =>
      exact (findAddrOverlap_none_iff e1.writeAddrs e2.writeAddrs).mp ho

theorem findConflictWith_isNone_implies {e : CoreEffect} {es : List CoreEffect}
    (h : (findConflictWith e es).isNone = true) : ∀ e' ∈ es, WriteDisjoint e e' := by
  induction es with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
      unfold findConflictWith at h
      cases hpc : pairConflict e hd with
      | some a => simp [hpc] at h
      | none =>
          simp only [hpc] at h
          intro e' he'
          cases he' with
          | head => exact pairConflict_isNone_implies_writeDisjoint (by simp [hpc])
          | tail _ htl => exact ih h e' htl

theorem separated_implies_pairwiseWriteDisjoint {es : List CoreEffect}
    (h : separated es = true) : PairwiseWriteDisjoint es := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons hd tl ih =>
      unfold separated findConflict at h
      cases hcw : findConflictWith hd tl with
      | some c => simp [hcw] at h
      | none =>
          simp only [hcw] at h
          refine List.Pairwise.cons ?_ (ih h)
          exact findConflictWith_isNone_implies (by simp [hcw])

/-- Universal concurrency order-independence meta-theorem: for ANY kernel and ANY
    `separated` per-core effects, merging writes in ANY permutation order yields the same `BufferStore`. -/
theorem denoteGrid_merge_order_independent (gm0 : BufferStore) {es1 es2 : List CoreEffect}
    (hperm : es1.Perm es2) (hsep : separated es1 = true) :
    mergeEffects gm0 es1 = mergeEffects gm0 es2 :=
  foldl_applyCoreEffect_perm hperm (separated_implies_pairwiseWriteDisjoint hsep)

/-! ## Loop Invariant & Relational Loop Equivalence (`scf.for`) -/

theorem runForTrips_invariant (Inv : CoreState → Int → Prop)
    (stepOnce : CoreState → Int → Except VerifyError CoreState) (step : Int)
    (hstep : ∀ st iv, Inv st iv → st.halted = false →
      ∃ st', stepOnce st iv = .ok st' ∧ st'.halted = false ∧ Inv st' (iv + step)) :
    ∀ n iv st, Inv st iv → st.halted = false →
      ∃ st', runForTrips stepOnce iv step n st = .ok st' ∧
        st'.halted = false ∧ Inv st' (iv + step * Int.ofNat n) := by
  intro n
  induction n with
  | zero =>
      intro iv st hInv hnh
      refine ⟨st, rfl, hnh, ?_⟩
      simpa using hInv
  | succ k ih =>
      intro iv st hInv hnh
      rcases hstep st iv hInv hnh with ⟨st1, hok1, hnh1, hInv1⟩
      rcases ih (iv + step) st1 hInv1 hnh1 with ⟨st2, hok2, hnh2, hInv2⟩
      refine ⟨st2, ?_, hnh2, ?_⟩
      · unfold runForTrips
        simp only [hnh, Bool.false_eq_true, ↓reduceIte, hok1]
        exact hok2
      · have hidx : iv + step + step * Int.ofNat k = iv + step * Int.ofNat (k + 1) := by
          have : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
          rw [this, Int.mul_add, Int.mul_one]
          omega
        rwa [← hidx]

theorem runForTrips_rel (Rel : CoreState → CoreState → Int → Prop)
    (stepB stepA : CoreState → Int → Except VerifyError CoreState) (step : Int)
    (hstep : ∀ stB stA iv, Rel stB stA iv → stB.halted = false → stA.halted = false →
      ∃ stB' stA', stepB stB iv = .ok stB' ∧ stepA stA iv = .ok stA' ∧
        stB'.halted = false ∧ stA'.halted = false ∧ Rel stB' stA' (iv + step)) :
    ∀ n iv stB stA, Rel stB stA iv → stB.halted = false → stA.halted = false →
      ∃ stB' stA', runForTrips stepB iv step n stB = .ok stB' ∧
        runForTrips stepA iv step n stA = .ok stA' ∧
        stB'.halted = false ∧ stA'.halted = false ∧ Rel stB' stA' (iv + step * Int.ofNat n) := by
  intro n
  induction n with
  | zero =>
      intro iv stB stA hRel hb ha
      refine ⟨stB, stA, rfl, rfl, hb, ha, ?_⟩
      simpa using hRel
  | succ k ih =>
      intro iv stB stA hRel hb ha
      rcases hstep stB stA iv hRel hb ha with ⟨stB1, stA1, okB1, okA1, hb1, ha1, hRel1⟩
      rcases ih (iv + step) stB1 stA1 hRel1 hb1 ha1 with ⟨stB2, stA2, okB2, okA2, hb2, ha2, hRel2⟩
      refine ⟨stB2, stA2, ?_, ?_, hb2, ha2, ?_⟩
      · unfold runForTrips
        simp only [hb, Bool.false_eq_true, ↓reduceIte, okB1]
        exact okB2
      · unfold runForTrips
        simp only [ha, Bool.false_eq_true, ↓reduceIte, okA1]
        exact okA2
      · have hidx : iv + step + step * Int.ofNat k = iv + step * Int.ofNat (k + 1) := by
          have : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
          rw [this, Int.mul_add, Int.mul_one]
          omega
        rwa [← hidx]

/-! ## Parametric 1D Grid & Partitioned Read/Write Footprints -/

private theorem flatMap_singleton {α β : Type} (f : α → β) (xs : List α) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      show f x :: xs.flatMap (fun y => [f y]) = f x :: xs.map f
      exact congrArg (f x :: ·) ih

theorem GridDim.allCores_1d (gx : Nat) :
    GridDim.allCores { gx := gx, gy := 1, gz := 1 } =
    (List.range gx).map (fun px => ({ px := px, py := 0, pz := 0 } : CoreId)) := by
  simp only [GridDim.allCores, List.range_one, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_cons, List.map_nil]
  exact flatMap_singleton (fun px : Nat => ({ px := px, py := 0, pz := 0 } : CoreId)) (List.range gx)

private theorem findAddrOverlap_none_of_buf_disj (xs ys : List Addr) (outBid : BufId)
    (hx : ∀ a ∈ xs, a.1 ≠ outBid) (hy : ∀ a ∈ ys, a.1 = outBid) :
    findAddrOverlap xs ys = none := by
  rw [findAddrOverlap_none_iff]
  intro a haX haY
  exact absurd (hy a haY) (hx a haX)

private theorem findAddrOverlap_none_of_buf_disj' (xs ys : List Addr) (outBid : BufId)
    (hx : ∀ a ∈ xs, a.1 = outBid) (hy : ∀ a ∈ ys, a.1 ≠ outBid) :
    findAddrOverlap xs ys = none := by
  rw [findAddrOverlap_none_iff]
  intro a haX haY
  exact absurd (hx a haX) (hy a haY)

theorem pairConflict_none_of_rw_partition {e1 e2 : CoreEffect} {outBid : BufId}
    (hr1 : ∀ a ∈ e1.reads, a.1 ≠ outBid) (hw1 : ∀ a ∈ e1.writeAddrs, a.1 = outBid)
    (hr2 : ∀ a ∈ e2.reads, a.1 ≠ outBid) (hw2 : ∀ a ∈ e2.writeAddrs, a.1 = outBid)
    (hdisj : WriteDisjoint e1 e2) :
    pairConflict e1 e2 = none := by
  have hww : findAddrOverlap e1.writeAddrs e2.writeAddrs = none :=
    (findAddrOverlap_none_iff _ _).mpr hdisj
  have hrw : findAddrOverlap e1.reads e2.writeAddrs = none :=
    findAddrOverlap_none_of_buf_disj e1.reads e2.writeAddrs outBid hr1 hw2
  have hwr : findAddrOverlap e1.writeAddrs e2.reads = none :=
    findAddrOverlap_none_of_buf_disj' e1.writeAddrs e2.reads outBid hw1 hr2
  simp [pairConflict, hww, hrw, hwr]

private theorem findConflictWith_none_of_rw {e : CoreEffect} {es : List CoreEffect} {outBid : BufId}
    (hr : ∀ a ∈ e.reads, a.1 ≠ outBid) (hw : ∀ a ∈ e.writeAddrs, a.1 = outBid)
    (hall : ∀ e' ∈ es, (∀ a ∈ e'.reads, a.1 ≠ outBid) ∧ (∀ a ∈ e'.writeAddrs, a.1 = outBid))
    (hdisj : ∀ e' ∈ es, WriteDisjoint e e') :
    findConflictWith e es = none := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
      have hhd := hall hd List.mem_cons_self
      have hpc : pairConflict e hd = none :=
        pairConflict_none_of_rw_partition hr hw hhd.1 hhd.2 (hdisj hd List.mem_cons_self)
      unfold findConflictWith
      rw [hpc]
      exact ih
        (fun e' he' => hall e' (List.mem_cons_of_mem hd he'))
        (fun e' he' => hdisj e' (List.mem_cons_of_mem hd he'))

theorem separated_of_rw_partition {es : List CoreEffect} {outBid : BufId}
    (hall : ∀ e ∈ es, (∀ a ∈ e.reads, a.1 ≠ outBid) ∧ (∀ a ∈ e.writeAddrs, a.1 = outBid))
    (hpw : PairwiseWriteDisjoint es) :
    separated es = true := by
  unfold separated
  suffices h : findConflict es = none by simp [h]
  induction es with
  | nil => rfl
  | cons hd tl ih =>
      have hhd := hall hd List.mem_cons_self
      have htl : ∀ e' ∈ tl, (∀ a ∈ e'.reads, a.1 ≠ outBid) ∧ (∀ a ∈ e'.writeAddrs, a.1 = outBid) :=
        fun e' he' => hall e' (List.mem_cons_of_mem hd he')
      have hdisj : ∀ e' ∈ tl, WriteDisjoint hd e' := by
        cases hpw with
        | cons hhead _ => exact hhead
      have hpw_tl : PairwiseWriteDisjoint tl := by
        cases hpw with
        | cons _ htail => exact htail
      unfold findConflict
      rw [findConflictWith_none_of_rw hhd.1 hhd.2 htl hdisj]
      exact ih htl hpw_tl

theorem denoteCoresAux_map_ok (k : KernelFunc) (grid : GridDim) (mkEnv : CoreId → Env)
    (gm0 : BufferStore) (f : CoreId → CoreEffect) (cs : List CoreId)
    (hcore : ∀ c ∈ cs, denoteCore k (grid.linearId c) (mkEnv c) gm0 = .ok (f c)) :
    denoteCoresAux k grid mkEnv gm0 cs = .ok (cs.map f) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      unfold denoteCoresAux
      rw [hcore c List.mem_cons_self]
      rw [ih (fun c' hc' => hcore c' (List.mem_cons_of_mem c hc'))]
      rfl

inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : ListRel R [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} : R x y → ListRel R xs ys → ListRel R (x :: xs) (y :: ys)

theorem applyCoreEffect_writes_eq (s : BufferStore) {e1 e2 : CoreEffect}
    (hw : e1.writes = e2.writes) :
    applyCoreEffect s e1 = applyCoreEffect s e2 := by
  simp [applyCoreEffect, hw]

theorem mergeEffects_writes_eq (gm0 : BufferStore) {es1 es2 : List CoreEffect}
    (h : ListRel (fun e1 e2 => e1.writes = e2.writes) es1 es2) :
    mergeEffects gm0 es1 = mergeEffects gm0 es2 := by
  unfold mergeEffects
  induction h generalizing gm0 with
  | nil => rfl
  | cons hhead _ ih =>
      simp only [List.foldl]
      rw [applyCoreEffect_writes_eq gm0 hhead]
      exact ih _

theorem denoteGridOutput_eq_of_core_writes_eq (kB kA : KernelFunc) (grid : GridDim)
    (mkEnvB mkEnvA : CoreId → Env) (gm0 : BufferStore) (outBid : BufId)
    (fB fA : CoreId → CoreEffect)
    (hB : ∀ c ∈ grid.allCores, denoteCore kB (grid.linearId c) (mkEnvB c) gm0 = .ok (fB c))
    (hA : ∀ c ∈ grid.allCores, denoteCore kA (grid.linearId c) (mkEnvA c) gm0 = .ok (fA c))
    (hsepB : separated (grid.allCores.map fB) = true)
    (hsepA : separated (grid.allCores.map fA) = true)
    (hw : ∀ c ∈ grid.allCores, (fB c).writes = (fA c).writes) :
    denoteGridOutput kB grid mkEnvB gm0 outBid =
    denoteGridOutput kA grid mkEnvA gm0 outBid := by
  unfold denoteGridOutput denoteGrid
  rw [denoteCoresAux_map_ok kB grid mkEnvB gm0 fB grid.allCores hB]
  rw [denoteCoresAux_map_ok kA grid mkEnvA gm0 fA grid.allCores hA]
  dsimp only
  have hfcB : findConflict (grid.allCores.map fB) = none := by
    unfold separated at hsepB
    cases h : findConflict (grid.allCores.map fB) with
    | none => rfl
    | some _ => simp [h] at hsepB
  have hfcA : findConflict (grid.allCores.map fA) = none := by
    unfold separated at hsepA
    cases h : findConflict (grid.allCores.map fA) with
    | none => rfl
    | some _ => simp [h] at hsepA
  rw [hfcB, hfcA]
  dsimp only
  have hfa : ListRel (fun e1 e2 => e1.writes = e2.writes)
      (grid.allCores.map fB) (grid.allCores.map fA) := by
    suffices h : ∀ cs : List CoreId, (∀ c ∈ cs, (fB c).writes = (fA c).writes) →
        ListRel (fun e1 e2 => e1.writes = e2.writes) (cs.map fB) (cs.map fA) from
      h grid.allCores hw
    intro cs hcs
    induction cs with
    | nil => exact ListRel.nil
    | cons c cs' ih =>
        exact ListRel.cons (hcs c List.mem_cons_self)
          (ih (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')))
  rw [mergeEffects_writes_eq gm0 hfa]

/-! ## Store & Effect Equivalence Preservation (for `FVal.equiv`) -/

def storeEquivAt (s1 s2 : BufferStore) (bid : BufId) : Prop :=
  ∃ xs ys, s1.find? bid = some xs ∧ s2.find? bid = some ys ∧ listEquiv xs ys

theorem elemEquiv_refl (x : ElemVal) : elemEquiv x x := by
  cases x with
  | f32 v =>
      cases v <;> simp [elemEquiv, FVal.equiv, QVal.equiv]
  | _ => rfl

theorem listEquiv_refl (xs : List ElemVal) : listEquiv xs xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨elemEquiv_refl x, ih⟩

theorem setAt_listEquiv {xs ys : List ElemVal} (hxy : listEquiv xs ys)
    (i : Nat) {u v : ElemVal} (huv : elemEquiv u v) :
    listEquiv (BufferStore.setAt xs i u) (BufferStore.setAt ys i v) := by
  induction xs generalizing ys i with
  | nil =>
      cases ys with
      | nil => trivial
      | cons _ _ => exact False.elim hxy
  | cons x xs ih =>
      cases ys with
      | nil => exact False.elim hxy
      | cons y ys =>
          cases i with
          | zero => exact ⟨huv, hxy.2⟩
          | succ n => exact ⟨hxy.1, ih hxy.2 n⟩

theorem applyWrite_storeEquivAt {s1 s2 : BufferStore} {outBid : BufId}
    (hs : storeEquivAt s1 s2 outBid)
    {w1 w2 : Addr × ElemVal} (ha : w1.1 = w2.1) (hv : elemEquiv w1.2 w2.2) :
    storeEquivAt (applyWrite s1 w1) (applyWrite s2 w2) outBid := by
  rcases w1 with ⟨⟨b1, i1⟩, v1⟩
  rcases w2 with ⟨⟨b2, i2⟩, v2⟩
  cases ha
  by_cases hb : b1 = outBid
  · subst hb
    rcases hs with ⟨xs, ys, hx, hy, hxy⟩
    refine ⟨BufferStore.setAt xs i1 v1, BufferStore.setAt ys i1 v2, ?_, ?_, setAt_listEquiv hxy i1 hv⟩
    · simp [applyWrite, hx, BufferStore.find?_update_self]
    · simp [applyWrite, hy, BufferStore.find?_update_self]
  · rcases hs with ⟨xs, ys, hx, hy, hxy⟩
    refine ⟨xs, ys, ?_, ?_, hxy⟩
    · unfold applyWrite
      cases hf : s1.find? b1 with
      | none => exact hx
      | some buf => rw [BufferStore.find?_update_ne _ _ _ _ hb]; exact hx
    · unfold applyWrite
      cases hf : s2.find? b1 with
      | none => exact hy
      | some buf => rw [BufferStore.find?_update_ne _ _ _ _ hb]; exact hy

theorem applyCoreEffect_storeEquivAt {s1 s2 : BufferStore} {outBid : BufId}
    (hs : storeEquivAt s1 s2 outBid) {e1 e2 : CoreEffect}
    (hw : ListRel (fun w1 w2 => w1.1 = w2.1 ∧ elemEquiv w1.2 w2.2) e1.writes e2.writes) :
    storeEquivAt (applyCoreEffect s1 e1) (applyCoreEffect s2 e2) outBid := by
  rcases e1 with ⟨_, _, ws1⟩
  rcases e2 with ⟨_, _, ws2⟩
  unfold applyCoreEffect
  simp only at hw ⊢
  induction hw generalizing s1 s2 with
  | nil => exact hs
  | cons hhead _ ih => exact ih (applyWrite_storeEquivAt hs hhead.1 hhead.2)

theorem foldl_applyCoreEffect_storeEquivAt {s1 s2 : BufferStore} {outBid : BufId}
    (hs : storeEquivAt s1 s2 outBid) {es1 es2 : List CoreEffect}
    (h : ListRel
      (fun e1 e2 => ListRel (fun w1 w2 => w1.1 = w2.1 ∧ elemEquiv w1.2 w2.2) e1.writes e2.writes)
      es1 es2) :
    storeEquivAt (es1.foldl applyCoreEffect s1) (es2.foldl applyCoreEffect s2) outBid := by
  induction h generalizing s1 s2 with
  | nil => exact hs
  | cons hhead _ ih => exact ih (applyCoreEffect_storeEquivAt hs hhead)

theorem mergeEffects_storeEquivAt {gm0 : BufferStore} {outBid : BufId} {initBuf : List ElemVal}
    (hinit : gm0.find? outBid = some initBuf) {es1 es2 : List CoreEffect}
    (h : ListRel
      (fun e1 e2 => ListRel (fun w1 w2 => w1.1 = w2.1 ∧ elemEquiv w1.2 w2.2) e1.writes e2.writes)
      es1 es2) :
    storeEquivAt (mergeEffects gm0 es1) (mergeEffects gm0 es2) outBid :=
  foldl_applyCoreEffect_storeEquivAt ⟨initBuf, initBuf, hinit, hinit, listEquiv_refl initBuf⟩ h

theorem denoteGridOutput_equiv_of_core_writes_equiv (kB kA : KernelFunc) (grid : GridDim)
    (mkEnvB mkEnvA : CoreId → Env) (gm0 : BufferStore) (outBid : BufId)
    {initBuf : List ElemVal} (hinit : gm0.find? outBid = some initBuf)
    (fB fA : CoreId → CoreEffect)
    (hB : ∀ c ∈ grid.allCores, denoteCore kB (grid.linearId c) (mkEnvB c) gm0 = .ok (fB c))
    (hA : ∀ c ∈ grid.allCores, denoteCore kA (grid.linearId c) (mkEnvA c) gm0 = .ok (fA c))
    (hsepB : separated (grid.allCores.map fB) = true)
    (hsepA : separated (grid.allCores.map fA) = true)
    (hw : ∀ c ∈ grid.allCores,
      ListRel (fun w1 w2 => w1.1 = w2.1 ∧ elemEquiv w1.2 w2.2) (fB c).writes (fA c).writes) :
    GridPairEquivAt kB kA grid grid mkEnvB mkEnvA gm0 outBid := by
  have hfa : ListRel
      (fun e1 e2 => ListRel (fun w1 w2 => w1.1 = w2.1 ∧ elemEquiv w1.2 w2.2) e1.writes e2.writes)
      (grid.allCores.map fB) (grid.allCores.map fA) := by
    suffices h : ∀ cs : List CoreId,
        (∀ c ∈ cs, ListRel (fun w1 w2 => w1.1 = w2.1 ∧ elemEquiv w1.2 w2.2) (fB c).writes (fA c).writes) →
        ListRel
          (fun e1 e2 => ListRel (fun w1 w2 => w1.1 = w2.1 ∧ elemEquiv w1.2 w2.2) e1.writes e2.writes)
          (cs.map fB) (cs.map fA) from
      h grid.allCores hw
    intro cs hcs
    induction cs with
    | nil => exact ListRel.nil
    | cons c cs' ih =>
        exact ListRel.cons (hcs c List.mem_cons_self)
          (ih (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')))
  rcases mergeEffects_storeEquivAt hinit hfa with ⟨outB, outA, hfb, hfaOut, heq⟩
  have hfcB : findConflict (grid.allCores.map fB) = none := by
    unfold separated at hsepB
    cases h : findConflict (grid.allCores.map fB) with
    | none => rfl
    | some _ => simp [h] at hsepB
  have hfcA : findConflict (grid.allCores.map fA) = none := by
    unfold separated at hsepA
    cases h : findConflict (grid.allCores.map fA) with
    | none => rfl
    | some _ => simp [h] at hsepA
  refine ⟨outB, outA, ?_, ?_, heq⟩
  · unfold denoteGridOutput denoteGrid
    rw [denoteCoresAux_map_ok kB grid mkEnvB gm0 fB grid.allCores hB]
    dsimp only
    rw [hfcB]
    dsimp only
    simp [hfb]
  · unfold denoteGridOutput denoteGrid
    rw [denoteCoresAux_map_ok kA grid mkEnvA gm0 fA grid.allCores hA]
    dsimp only
    rw [hfcA]
    dsimp only
    simp [hfaOut]

/-! ## Parametric Tile-4 Index, MemRefView, and IEEE `maxSelect` Helpers -/

def tile4Len (base N : Nat) : Nat :=
  min (base + 4) (max base N) - base

theorem tile4Len_le4 (base N : Nat) : tile4Len base N ≤ 4 := by
  simp [tile4Len]
  omega

theorem tile4Len_cases (base N : Nat) :
    tile4Len base N = 0 ∨ tile4Len base N = 1 ∨ tile4Len base N = 2 ∨
    tile4Len base N = 3 ∨ tile4Len base N = 4 := by
  have h := tile4Len_le4 base N
  omega

theorem tile4Len_pos_bounds {base N : Nat} (h : 0 < tile4Len base N) :
    base + tile4Len base N ≤ N := by
  simp only [tile4Len] at h ⊢
  omega

theorem tile4Len_add_le_max (base N : Nat) : base + tile4Len base N ≤ max base N := by
  simp [tile4Len]
  omega

theorem after_tile_offset_zero (base : Nat) :
    evalScalarBin .maxsi
      (evalScalarBin .subi
        (evalScalarBin .minsi (Int.ofNat base + 4) (evalScalarBin .maxsi (Int.ofNat base) 0))
        (Int.ofNat base))
      0 = 0 := by
  simp [evalScalarBin]
  omega

theorem evalScalarBin_muli (a b : Int) : evalScalarBin .muli a b = a * b := rfl
theorem evalScalarBin_addi (a b : Int) : evalScalarBin .addi a b = a + b := rfl

theorem before_tile_len_eq (base N : Nat) :
    evalScalarBin .subi
      (evalScalarBin .minsi (Int.ofNat base + 4) (evalScalarBin .maxsi (Int.ofNat base) (Int.ofNat N)))
      (Int.ofNat base) = Int.ofNat (tile4Len base N) := by
  simp [evalScalarBin, tile4Len]
  omega

theorem after_tile_len_eq (base N : Nat) :
    evalScalarBin .subi
      (evalScalarBin .minsi
        (evalScalarBin .addi
          (evalScalarBin .subi
            (evalScalarBin .minsi (Int.ofNat base + 4) (evalScalarBin .maxsi (Int.ofNat base) 0))
            (Int.ofNat base))
          (evalScalarBin .subi (Int.ofNat base + 4)
            (evalScalarBin .minsi (Int.ofNat base + 4) (evalScalarBin .maxsi (Int.ofNat base) 0))))
        (evalScalarBin .subi
          (evalScalarBin .minsi (Int.ofNat base + 4) (evalScalarBin .maxsi (Int.ofNat base) (Int.ofNat N)))
          (Int.ofNat base)))
      (evalScalarBin .maxsi
        (evalScalarBin .subi
          (evalScalarBin .minsi (Int.ofNat base + 4) (evalScalarBin .maxsi (Int.ofNat base) 0))
          (Int.ofNat base))
        0)
    = Int.ofNat (tile4Len base N) := by
  simp [evalScalarBin, tile4Len]
  omega

theorem list_of_length_eq_0 {α : Type} {xs : List α} (h : xs.length = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons _ _ => simp at h

theorem checkViewBounds1D_size_zero (op : String) (store : BufferStore) {bid : BufId}
    {buf : List ElemVal} (hf : store.find? bid = some buf) (off : Int) :
    MemRefView.checkViewBounds1D op store
      { bufId := bid, offset := off, sizes := [0], strides := [1] } = .ok buf := by
  unfold MemRefView.checkViewBounds1D
  rw [hf]
  rfl

theorem readMemView_zero (op : String) (st : CoreState) {bid : BufId}
    {buf : List ElemVal} (hub : st.ub.find? bid = none)
    (hgm : st.gm.find? bid = some buf) (off : Int) (rejectUndef : Bool) :
    readMemView op st { bufId := bid, offset := off, sizes := [0], strides := [1] } rejectUndef =
    .ok ([], st) := by
  rcases st with ⟨env, gm, ubBuf, nextAllocId, reads, writes, halted⟩
  simp only at hub hgm
  unfold readMemView MemRefView.readSlice1D
  dsimp only
  rw [hub, checkViewBounds1D_size_zero op gm hgm off]
  dsimp only [Bind.bind, Except.bind, MemRefView.size1D, MemRefView.stride1D, BEq.beq]
  have ha0 : ({ bufId := bid, offset := off, sizes := [0], strides := [1] } : MemRefView).addrs1D = [] := rfl
  cases buf with
  | nil =>
      by_cases h0 : off = 0
      · subst h0
        cases rejectUndef <;>
          simp [MemRefView.checkNoUndef, MemRefView.checkNoUndefAux, ha0]
      · cases rejectUndef <;>
          simp [h0, MemRefView.readSliceAux, MemRefView.checkNoUndef, MemRefView.checkNoUndefAux, ha0]
  | cons hd tl =>
      simp [MemRefView.readSliceAux]
      cases rejectUndef <;>
        simp [MemRefView.checkNoUndef, MemRefView.checkNoUndefAux, ha0]

private theorem writeSlice1D_zero (op : String) (store : BufferStore) {bid : BufId}
    {buf : List ElemVal} (hf : store.find? bid = some buf) (off : Int) :
    MemRefView.writeSlice1D op store { bufId := bid, offset := off, sizes := [0], strides := [1] } [] =
    .ok (store.update bid buf) := by
  unfold MemRefView.writeSlice1D
  dsimp only [MemRefView.size1D, MemRefView.stride1D, BEq.beq]
  rw [if_neg (by simp)]
  rw [checkViewBounds1D_size_zero op store hf off]
  dsimp only [Bind.bind, Except.bind, MemRefView.size1D, MemRefView.stride1D]
  cases buf with
  | nil =>
      by_cases h0 : off = 0
      · subst h0; simp
      · simp [h0, MemRefView.writeSliceAux]
  | cons hd tl =>
      have hfalse : (off == 0 && (1 : Int) == 1 && (0 == (hd :: tl).length)) = false := by
        simp
      simp [MemRefView.writeSliceAux]

theorem writeMemView_global_zero (op : String) (st : CoreState) {bid : BufId}
    {outBuf : List ElemVal} (hub : st.ub.find? bid = none)
    (hgm : st.gm.find? bid = some outBuf) (off : Int) (rejectUndef : Bool) :
    ∃ gm' outBuf',
      writeMemView op st { bufId := bid, offset := off, sizes := [0], strides := [1] } [] rejectUndef =
      .ok (CoreState.mk st.env gm' st.ub st.nextAllocId st.reads st.writes st.halted) ∧
      gm'.find? bid = some outBuf' ∧ outBuf'.length = outBuf.length ∧
      (∀ b, b ≠ bid → gm'.find? b = st.gm.find? b) := by
  rcases st with ⟨env, gm, ubBuf, nextAllocId, reads, writes, halted⟩
  simp only at hub hgm ⊢
  unfold writeMemView
  dsimp only
  rw [hub]
  have hw0 := writeSlice1D_zero op gm hgm off
  have hrec0 : recordViewWrites { bufId := bid, offset := off, sizes := [0], strides := [1] } [] writes = writes := rfl
  cases rejectUndef
  · refine ⟨gm.update bid outBuf, outBuf, ?_, BufferStore.find?_update_self _ _ _, rfl, ?_⟩
    · simp only [hw0, hrec0]; rfl
    · intro b hb; exact BufferStore.find?_update_ne gm bid b outBuf (Ne.symm hb)
  · refine ⟨gm.update bid outBuf, outBuf, ?_, BufferStore.find?_update_self _ _ _, rfl, ?_⟩
    · simp only [MemRefView.checkNoUndef, MemRefView.checkNoUndefAux, hw0, hrec0]; rfl
    · intro b hb; exact BufferStore.find?_update_ne gm bid b outBuf (Ne.symm hb)

theorem denoteStmt_memrefCopy_zero (st : CoreState) (srcVar dstVar : VarId)
    {srcBid ubBid : BufId} {xs : List ElemVal} {ubBuf : List ElemVal} (off : Int)
    (hsrc : st.env.find? srcVar = some (.view { bufId := srcBid, offset := off, sizes := [0], strides := [1] }))
    (hdst : st.env.find? dstVar = some (.view { bufId := ubBid, offset := 0, sizes := [0], strides := [1] }))
    (hubSrc : st.ub.find? srcBid = none)
    (hgmSrc : st.gm.find? srcBid = some xs)
    (hubDst : st.ub.find? ubBid = some ubBuf) :
    denoteStmt st (.memrefCopy srcVar dstVar) =
      .ok (CoreState.mk st.env st.gm (st.ub.update ubBid ubBuf) st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, r, w, halted⟩
  simp only at hsrc hdst hubSrc hgmSrc hubDst ⊢
  unfold denoteStmt
  dsimp only [getView]
  rw [hsrc, hdst]
  dsimp only
  rw [readMemView_zero "memref.copy(src)" (CoreState.mk env gm ub nxt r w halted) hubSrc hgmSrc off true]
  dsimp only [Bind.bind, Except.bind]
  unfold writeMemView
  dsimp only
  rw [hubDst]
  rw [writeSlice1D_zero "memref.copy(dst)" ub hubDst 0]

theorem ub_find?_lt_1000_of_cons (nxt : Nat) (v : List ElemVal) (ub : BufferStore)
    (hub : ∀ (j : Nat), j < 1000 → BufferStore.find? ub j = none) :
    ∀ (b : Nat), b < 1000 → BufferStore.find? ((1000 + nxt, v) :: ub) b = none := by
  intro b hb
  have hne : (1000 + nxt == b) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    omega
  simp only [BufferStore.find?, hne]
  exact hub b hb

theorem ub_find?_lt_1000_of_update (k : Nat) (v : List ElemVal) (ub : BufferStore)
    (hk : 1000 ≤ k) (hub : ∀ (j : Nat), j < 1000 → BufferStore.find? ub j = none) :
    ∀ (b : Nat), b < 1000 → BufferStore.find? (BufferStore.update ub k v) b = none := by
  intro b hb
  have hne : k ≠ b := by omega
  rw [BufferStore.find?_update_ne ub k b v hne]
  exact hub b hb

theorem checkViewBounds1D_unit_stride (op : String) (store : BufferStore) {bid : BufId}
    {buf : List ElemVal} (hf : store.find? bid = some buf) (off sz : Nat)
    (hle : off + sz ≤ buf.length) :
    MemRefView.checkViewBounds1D op store
      { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } = .ok buf := by
  unfold MemRefView.checkViewBounds1D
  rw [hf]
  simp only [MemRefView.size1D, MemRefView.stride1D]
  by_cases hsz : sz = 0
  · simp [hsz]
  · have hpos : (sz == 0) = false := beq_false_of_ne hsz
    have h0 : (0 : Int) ≤ Int.ofNat off := Int.natCast_nonneg _
    simp [hpos]
    exact fun h => absurd h (Nat.not_lt.mpr hle)

theorem readSliceAux_of_lt (buf : List ElemVal) (bid off : Nat) :
    ∀ (szList : List Nat) (k : Nat), off + k ≤ buf.length →
      MemRefView.readSliceAux buf { bufId := bid, offset := Int.ofNat off, sizes := szList, strides := [1] } k
        = (buf.drop off).take k := by
  intro szList k hk
  induction k with
  | zero => simp [MemRefView.readSliceAux]
  | succ n ih =>
      have hn : off + n ≤ buf.length := Nat.le_of_succ_le hk
      unfold MemRefView.readSliceAux
      rw [ih hn]
      have ha : ({ bufId := bid, offset := Int.ofNat off, sizes := szList, strides := [1] } : MemRefView).addrAt1D n = Int.ofNat (off + n) := by
        simp [MemRefView.addrAt1D, MemRefView.stride1D]
      rw [ha]
      have hto : (Int.ofNat (off + n)).toNat = off + n := rfl
      have hlt : off + n < buf.length := by omega
      dsimp only
      rw [hto, List.getElem?_eq_getElem hlt]
      rw [List.take_succ_eq_append_getElem (by simp [List.length_drop]; omega)]
      simp [List.getElem_drop]

theorem readSlice1D_unit_stride (op : String) (store : BufferStore) {bid : BufId}
    {buf : List ElemVal} (hf : store.find? bid = some buf) (off sz : Nat)
    (hle : off + sz ≤ buf.length) :
    MemRefView.readSlice1D op store
      { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] }
      = .ok ((buf.drop off).take sz) := by
  unfold MemRefView.readSlice1D
  rw [checkViewBounds1D_unit_stride op store hf off sz hle]
  dsimp only [Bind.bind, Except.bind]
  simp only [MemRefView.size1D, MemRefView.stride1D, BEq.beq]
  by_cases hcond : (off = 0 ∧ sz = buf.length)
  · rcases hcond with ⟨rfl, rfl⟩
    simp [List.drop_zero, List.take_length]
  · rw [if_neg (by
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hcond ⟨Int.ofNat.inj h.1.1, h.2⟩)]
    exact congrArg Except.ok (readSliceAux_of_lt buf bid off [sz] sz hle)

theorem checkNoUndefAux_of_all_defined (op : String) (v : MemRefView) (idx : Nat) :
    ∀ vals : List ElemVal, (∀ x ∈ vals, x.isUndef = false) →
      MemRefView.checkNoUndefAux op v idx vals = .ok ()
  | [], _ => rfl
  | x :: xs, h => by
      have hx : x.isUndef = false := h x List.mem_cons_self
      simp [MemRefView.checkNoUndefAux, hx]
      exact checkNoUndefAux_of_all_defined op v (idx + 1) xs (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem checkNoUndef_map_f32 (op : String) (v : MemRefView) (xs : List FVal) :
    MemRefView.checkNoUndef op v (xs.map ElemVal.f32) = .ok () := by
  apply checkNoUndefAux_of_all_defined
  intro y hy
  rcases List.mem_map.mp hy with ⟨f, _, rfl⟩
  rfl

theorem take_drop_map_f32 (xs : List FVal) (off sz : Nat) :
    ((xs.map ElemVal.f32).drop off).take sz = ((xs.drop off).take sz).map ElemVal.f32 := by
  have hd : ∀ (n : Nat) (l : List FVal), (l.map ElemVal.f32).drop n = (l.drop n).map ElemVal.f32 := by
    intro n
    induction n with
    | zero => intro l; rfl
    | succ k ih =>
        intro l
        cases l with
        | nil => rfl
        | cons _ tl => exact ih tl
  have ht : ∀ (n : Nat) (l : List FVal), (l.map ElemVal.f32).take n = (l.take n).map ElemVal.f32 := by
    intro n
    induction n with
    | zero => intro l; rfl
    | succ k ih =>
        intro l
        cases l with
        | nil => rfl
        | cons a tl => exact congrArg (ElemVal.f32 a :: ·) (ih tl)
  rw [hd, ht]

theorem readMemView_unit_stride_f32 (op : String) (st : CoreState) {bid : BufId}
    {xs : List FVal} (hub : st.ub.find? bid = none)
    (hgm : st.gm.find? bid = some (xs.map ElemVal.f32))
    (off sz : Nat) (hle : off + sz ≤ xs.length) (rejectUndef : Bool) :
    readMemView op st { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } rejectUndef =
    .ok (((xs.drop off).take sz).map ElemVal.f32,
         CoreState.mk st.env st.gm st.ub st.nextAllocId
           (st.reads ++ ({ bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } : MemRefView).addrs1D)
           st.writes st.halted) := by
  rcases st with ⟨env, gm, ubBuf, nextAllocId, reads, writes, halted⟩
  simp only at hub hgm ⊢
  unfold readMemView
  dsimp only
  rw [hub]
  have hle' : off + sz ≤ (xs.map ElemVal.f32).length := by simpa using hle
  rw [readSlice1D_unit_stride op gm hgm off sz hle', take_drop_map_f32]
  cases rejectUndef
  · rfl
  · dsimp only
    rw [checkNoUndef_map_f32]
    rfl

theorem addrs1DAux_mem {v : MemRefView} {k : Nat} {a : Addr}
    (hv : v.stride1D = 1) (h0 : ∃ off : Nat, v.offset = Int.ofNat off)
    (ha : a ∈ MemRefView.addrs1DAux v k) :
    ∃ off : Nat, v.offset = Int.ofNat off ∧ a.1 = v.bufId ∧ off ≤ a.2 ∧ a.2 < off + k := by
  rcases h0 with ⟨off, hoff⟩
  induction k generalizing a with
  | zero => cases ha
  | succ n ih =>
      unfold MemRefView.addrs1DAux at ha
      simp only [List.mem_append, List.mem_singleton] at ha
      cases ha with
      | inl hleft =>
          rcases ih hleft with ⟨off', hoff', hb, h1, h2⟩
          exact ⟨off', hoff', hb, h1, Nat.lt_succ_of_lt h2⟩
      | inr hright =>
          have haddr : v.addrAt1D n = Int.ofNat (off + n) := by
            simp [MemRefView.addrAt1D, hv, hoff]
          rw [hright, haddr]
          exact ⟨off, hoff, rfl, Nat.le_add_right off n, Nat.lt_succ_self (off + n)⟩

theorem recordViewWritesAux_mem {v : MemRefView} {vals : List ElemVal} {k : Nat}
    {ws : List (Addr × ElemVal)} {w : Addr × ElemVal}
    (hws : ∀ u ∈ ws, u.1.1 = v.bufId)
    (hw : w ∈ recordViewWritesAux v vals k ws) :
    w.1.1 = v.bufId := by
  have hupsert : ∀ (l : List (Addr × ElemVal)) (a : Addr) (x : ElemVal),
      (∀ u ∈ l, u.1.1 = v.bufId) → a.1 = v.bufId → ∀ u ∈ upsertWrite l a x, u.1.1 = v.bufId := by
    intro l a x hl ha u hu
    induction l with
    | nil =>
        simp only [upsertWrite, List.mem_singleton] at hu
        rw [hu]; exact ha
    | cons hd tl ih =>
        unfold upsertWrite at hu
        split at hu
        · cases hu with
          | head => exact ha
          | tail _ htl => exact hl _ (List.mem_cons_of_mem hd htl)
        · cases hu with
          | head => exact hl hd List.mem_cons_self
          | tail _ htl => exact ih (fun z hz => hl z (List.mem_cons_of_mem hd hz)) htl
  induction k generalizing w with
  | zero => exact hws w hw
  | succ n ih =>
      unfold recordViewWritesAux at hw
      exact hupsert _ (v.bufId, (v.addrAt1D n).toNat) _ (fun u hu => ih hu) rfl w hw

theorem setAt_length (xs : List ElemVal) (i : Nat) (v : ElemVal) :
    (BufferStore.setAt xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ xs ih =>
      cases i with
      | zero => rfl
      | succ n => simp [BufferStore.setAt, ih]

theorem writeSliceAux_length (v : MemRefView) (vals : List ElemVal) (k : Nat) (cur : List ElemVal) :
    (MemRefView.writeSliceAux v vals k cur).length = cur.length := by
  induction k generalizing cur with
  | zero => rfl
  | succ n ih =>
      unfold MemRefView.writeSliceAux
      rw [setAt_length, ih]

theorem writeMemView_global_unit_stride (op : String) (st : CoreState) {bid : BufId}
    {outBuf : List ElemVal} (hub : st.ub.find? bid = none)
    (hgm : st.gm.find? bid = some outBuf)
    (off sz : Nat) (vals : List ElemVal)
    (hlen : vals.length = sz) (hle : off + sz ≤ outBuf.length)
    (hdef : MemRefView.checkNoUndef op { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } vals = .ok ()) :
    ∃ gm' outBuf',
      writeMemView op st { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } vals true =
      .ok (CoreState.mk st.env gm' st.ub st.nextAllocId st.reads
        (recordViewWrites { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } vals st.writes)
        st.halted) ∧
      gm'.find? bid = some outBuf' ∧ outBuf'.length = outBuf.length ∧
      (∀ b, b ≠ bid → gm'.find? b = st.gm.find? b) := by
  rcases st with ⟨env, gm, ubBuf, nextAllocId, reads, writes, halted⟩
  simp only at hub hgm ⊢
  unfold writeMemView MemRefView.writeSlice1D
  dsimp only
  rw [hub, hdef]
  simp only [MemRefView.size1D, hlen, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [checkViewBounds1D_unit_stride op gm hgm off sz hle]
  dsimp only [Bind.bind, Except.bind]
  simp only [MemRefView.stride1D, BEq.beq]
  by_cases hcond : (off = 0 ∧ sz = outBuf.length)
  · rcases hcond with ⟨rfl, hsz⟩
    have hif : (decide (Int.ofNat 0 = 0) && decide True && decide (sz = outBuf.length)) = true := by
      simp [hsz]
    rw [if_pos hif]
    refine ⟨gm.update bid vals, vals, rfl, BufferStore.find?_update_self gm bid vals, ?_, ?_⟩
    · simp [hlen, hsz]
    · intro b hb; exact BufferStore.find?_update_ne gm bid b vals (Ne.symm hb)
  · rw [if_neg (by
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hcond ⟨Int.ofNat.inj h.1.1, h.2⟩)]
    refine ⟨gm.update bid (MemRefView.writeSliceAux { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } vals sz outBuf),
      MemRefView.writeSliceAux { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } vals sz outBuf,
      rfl, BufferStore.find?_update_self _ _ _, writeSliceAux_length _ _ _ _, ?_⟩
    · intro b hb; exact BufferStore.find?_update_ne gm bid b _ (Ne.symm hb)

/-- IEEE comparison-select max equals `FVal.maxnum` on all finite rationals (congruent under `QVal.equiv`). -/
theorem FVal.maxSelect_maxnum_congr {a1 a2 b : QVal} (ha : QVal.equiv a1 a2) :
    FVal.equiv
      (FVal.select (FVal.cmpOgt (.finite b) (.finite a1) || FVal.cmpUne (.finite b) (.finite b))
        (.finite b) (.finite a1))
      (FVal.maxnum (.finite b) (.finite a2)) := by
  have ha' : a1.num * (a2.den : Int) = a2.num * (a1.den : Int) := ha
  have hpa1 : (0 : Int) < a1.den := Int.natCast_pos.mpr a1.den_pos
  have hpa2 : (0 : Int) < a2.den := Int.natCast_pos.mpr a2.den_pos
  have hpb : (0 : Int) < b.den := Int.natCast_pos.mpr b.den_pos
  simp only [FVal.cmpOgt, FVal.cmpUne, FVal.select, FVal.maxnum, QVal.bgt, QVal.blt, QVal.beq]
  have hune : (!(b.num * (b.den : Int) == b.num * (b.den : Int))) = false := by simp
  simp only [hune, Bool.or_false]
  by_cases h1 : a1.num * (b.den : Int) < b.num * (a1.den : Int)
  · have h2 : ¬ b.num * (a2.den : Int) < a2.num * (b.den : Int) := by
      have hm1 : a1.num * (b.den : Int) * (a2.den : Int) < b.num * (a1.den : Int) * (a2.den : Int) :=
        Int.mul_lt_mul_of_pos_right h1 hpa2
      have hm2 : a1.num * (b.den : Int) * (a2.den : Int) = a2.num * (b.den : Int) * (a1.den : Int) := by
        calc a1.num * (b.den : Int) * (a2.den : Int)
            = a1.num * (a2.den : Int) * (b.den : Int) := Int.mul_right_comm _ _ _
          _ = a2.num * (a1.den : Int) * (b.den : Int) := by rw [ha']
          _ = a2.num * (b.den : Int) * (a1.den : Int) := Int.mul_right_comm _ _ _
      have hm3 : b.num * (a1.den : Int) * (a2.den : Int) = b.num * (a2.den : Int) * (a1.den : Int) :=
        Int.mul_right_comm _ _ _
      intro hlt
      have hm4 : b.num * (a2.den : Int) * (a1.den : Int) < a2.num * (b.den : Int) * (a1.den : Int) :=
        Int.mul_lt_mul_of_pos_right hlt hpa1
      omega
    simp [h1, h2, FVal.equiv, QVal.equiv]
  · by_cases h2 : b.num * (a2.den : Int) < a2.num * (b.den : Int)
    · simp [h1, h2, FVal.equiv, QVal.equiv, ha']
    · have heq : b.num * (a1.den : Int) = a1.num * (b.den : Int) := by
        have hm2 : a1.num * (b.den : Int) * (a2.den : Int) = a2.num * (b.den : Int) * (a1.den : Int) := by
          calc a1.num * (b.den : Int) * (a2.den : Int)
              = a1.num * (a2.den : Int) * (b.den : Int) := Int.mul_right_comm _ _ _
            _ = a2.num * (a1.den : Int) * (b.den : Int) := by rw [ha']
            _ = a2.num * (b.den : Int) * (a1.den : Int) := Int.mul_right_comm _ _ _
        have hm3 : b.num * (a1.den : Int) * (a2.den : Int) = b.num * (a2.den : Int) * (a1.den : Int) :=
          Int.mul_right_comm _ _ _
        have hnlt1 : b.num * (a1.den : Int) ≤ a1.num * (b.den : Int) := Int.not_lt.mp h1
        have hnlt2 : a2.num * (b.den : Int) ≤ b.num * (a2.den : Int) := Int.not_lt.mp h2
        have hp1 : b.num * (a1.den : Int) * (a2.den : Int) ≤ a1.num * (b.den : Int) * (a2.den : Int) :=
          Int.mul_le_mul_of_nonneg_right hnlt1 (Int.le_of_lt hpa2)
        have hp2 : a2.num * (b.den : Int) * (a1.den : Int) ≤ b.num * (a2.den : Int) * (a1.den : Int) :=
          Int.mul_le_mul_of_nonneg_right hnlt2 (Int.le_of_lt hpa1)
        have hm_eq : b.num * (a1.den : Int) * (a2.den : Int) = a1.num * (b.den : Int) * (a2.den : Int) := by omega
        exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hpa2) hm_eq
      simp [h2, FVal.equiv, QVal.equiv, heq]

theorem denoteStmts_nil (st : CoreState) : denoteStmts st [] = .ok st := rfl

theorem denoteStmts_cons_false (st st1 : CoreState) (s : Stmt) (rest : List Stmt)
    (hnh : st.halted = false) (h1 : denoteStmt st s = .ok st1) :
    denoteStmts st (s :: rest) = denoteStmts st1 rest := by
  conv => lhs; unfold denoteStmts
  simp [hnh, h1]

theorem denoteStmts_singleton_false (st st1 : CoreState) (s : Stmt)
    (hnh : st.halted = false) (h1 : denoteStmt st s = .ok st1) :
    denoteStmts st [s] = .ok st1 :=
  denoteStmts_cons_false st st1 s [] hnh h1

theorem denoteStmts_cons_error (st : CoreState) (s : Stmt) (rest : List Stmt)
    (hnh : st.halted = false) (e : VerifyError) (h1 : denoteStmt st s = .error e) :
    denoteStmts st (s :: rest) = .error e := by
  conv => lhs; unfold denoteStmts
  simp [hnh, h1]

theorem denoteStmts_cons_halted (st : CoreState) (s : Stmt) (rest : List Stmt)
    (hh : st.halted = true) :
    denoteStmts st (s :: rest) = .ok st := by
  conv => lhs; unfold denoteStmts
  simp [hh]

theorem denoteStmts_append (st : CoreState) (xs ys : List Stmt) :
    denoteStmts st (xs ++ ys) =
    match denoteStmts st xs with
    | .error e => .error e
    | .ok st' => denoteStmts st' ys := by
  induction xs generalizing st with
  | nil =>
      simp only [List.nil_append]
      rfl
  | cons s xs ih =>
      simp only [List.cons_append]
      cases hh : st.halted
      · cases h1 : denoteStmt st s with
        | error e =>
            rw [denoteStmts_cons_error st s (xs ++ ys) hh e h1]
            rw [denoteStmts_cons_error st s xs hh e h1]
        | ok st1 =>
            rw [denoteStmts_cons_false st st1 s (xs ++ ys) hh h1]
            rw [denoteStmts_cons_false st st1 s xs hh h1]
            exact ih st1
      · rw [denoteStmts_cons_halted st s (xs ++ ys) hh]
        rw [denoteStmts_cons_halted st s xs hh]
        cases ys with
        | nil => rfl
        | cons y yr => exact (denoteStmts_cons_halted st y yr hh).symm

theorem take_drop_succ {α : Type} (xs : List α) (off n : Nat) (h : off + n < xs.length) :
    (xs.drop off).take (n + 1) = (xs.drop off).take n ++ [xs[off + n]] := by
  rw [List.take_succ_eq_append_getElem (by simp [List.length_drop]; omega)]
  simp [List.getElem_drop]

theorem list_of_length_eq_1 {α : Type} {xs : List α} (h : xs.length = 1) : ∃ a0, xs = [a0] := by
  rcases xs with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp_all

theorem list_of_length_eq_2 {α : Type} {xs : List α} (h : xs.length = 2) : ∃ a0 a1, xs = [a0, a1] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp_all

theorem list_of_length_eq_3 {α : Type} {xs : List α} (h : xs.length = 3) : ∃ a0 a1 a2, xs = [a0, a1, a2] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all

theorem list_of_length_eq_4 {α : Type} {xs : List α} (h : xs.length = 4) : ∃ a0 a1 a2 a3, xs = [a0, a1, a2, a3] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp_all

theorem denoteStmt_memrefCopy_gm_to_ub4 (st : CoreState) (srcVar dstVar : VarId)
    {srcBid ubBid : BufId} {xs : List FVal} (off sz : Nat)
    (hsrc : st.env.find? srcVar = some (.view { bufId := srcBid, offset := Int.ofNat off, sizes := [sz], strides := [1] }))
    (hdst : st.env.find? dstVar = some (.view { bufId := ubBid, offset := 0, sizes := [sz], strides := [1] }))
    (hubSrc : st.ub.find? srcBid = none)
    (hgmSrc : st.gm.find? srcBid = some (xs.map ElemVal.f32))
    (hubDst : st.ub.find? ubBid = some (List.replicate 4 ElemVal.undef))
    (hle : off + sz ≤ xs.length) (hsz : sz ≤ 4) :
    denoteStmt st (.memrefCopy srcVar dstVar) =
      .ok (CoreState.mk st.env st.gm
        (st.ub.update ubBid (MemRefView.writeSliceAux { bufId := ubBid, offset := 0, sizes := [sz], strides := [1] }
          (((xs.drop off).take sz).map ElemVal.f32) sz (List.replicate 4 ElemVal.undef)))
        st.nextAllocId
        (st.reads ++ ({ bufId := srcBid, offset := Int.ofNat off, sizes := [sz], strides := [1] } : MemRefView).addrs1D)
        st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, r, w, halted⟩
  simp only at hsrc hdst hubSrc hgmSrc hubDst ⊢
  unfold denoteStmt
  dsimp only [getView]
  rw [hsrc, hdst]
  dsimp only
  rw [readMemView_unit_stride_f32 "memref.copy(src)" (CoreState.mk env gm ub nxt r w halted) hubSrc hgmSrc off sz hle true]
  dsimp only
  unfold writeMemView MemRefView.writeSlice1D
  dsimp only
  rw [hubDst]
  have hlen : (((xs.drop off).take sz).map ElemVal.f32).length = sz := by
    simp [List.length_take, List.length_drop]
    omega
  simp only [MemRefView.size1D, hlen, ne_eq, not_true_eq_false, ↓reduceIte]
  have h0eq : ({ bufId := ubBid, offset := 0, sizes := [sz], strides := [1] } : MemRefView) =
      { bufId := ubBid, offset := Int.ofNat 0, sizes := [sz], strides := [1] } := rfl
  rw [h0eq, checkViewBounds1D_unit_stride "memref.copy(dst)" ub hubDst 0 sz (by simpa using hsz)]
  dsimp only [Bind.bind, Except.bind, MemRefView.size1D, MemRefView.stride1D, BEq.beq]
  rcases Nat.eq_or_lt_of_le hsz with rfl | hlt4
  · rw [if_pos (by decide)]
    have h4 : (((xs.drop off).take 4).map ElemVal.f32).length = 4 := by
      simp [List.length_take, List.length_drop]; omega
    rcases list_of_length_eq_4 h4 with ⟨a0, a1, a2, a3, heq4⟩
    rw [heq4]
    rfl
  · rw [if_neg (by simp; omega)]

theorem match_denoteStmts_materialize_ret (coreIdx : Nat) (st : CoreState) (tVar vVar : VarId) {bid : BufId}
    {outBuf : List ElemVal} (off sz : Nat) (vals : List ElemVal)
    (ht : st.env.find? tVar = some (.tensor { shape := [sz], data := vals }))
    (hv : st.env.find? vVar = some (.view { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] }))
    (hub : st.ub.find? bid = none) (hgm : st.gm.find? bid = some outBuf)
    (hlen : vals.length = sz) (hle : off + sz ≤ outBuf.length)
    (hdef : MemRefView.checkNoUndef "bufferization.materialize_in_destination"
      { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } vals = .ok ())
    (hnh : st.halted = false) :
    (match denoteStmts st [.bufMaterialize tVar vVar, .ret] with
     | Except.error e => Except.error e
     | Except.ok ⟨_, _, _, _, reads, writes, _⟩ => Except.ok ({ coreIdx := coreIdx, reads := reads, writes := writes } : CoreEffect)) =
    .ok { coreIdx := coreIdx, reads := st.reads
        , writes := recordViewWrites { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } vals st.writes } := by
  rcases st with ⟨env, gm, ub, nxt, r, w, h⟩
  simp only at ht hv hub hgm hnh ⊢
  have h1 : denoteStmt (CoreState.mk env gm ub nxt r w h) (.bufMaterialize tVar vVar) =
      writeMemView "bufferization.materialize_in_destination" (CoreState.mk env gm ub nxt r w h)
        { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } vals true := by
    unfold denoteStmt
    dsimp only [getTensor, getView]
    rw [ht, hv]
  rcases writeMemView_global_unit_stride "bufferization.materialize_in_destination" (CoreState.mk env gm ub nxt r w h)
      hub hgm off sz vals hlen hle hdef with ⟨gm', _, hmat, _, _, _⟩
  rw [hmat] at h1
  rw [denoteStmts_cons_false (CoreState.mk env gm ub nxt r w h) _ (.bufMaterialize tVar vVar) [.ret] hnh h1]
  rw [denoteStmts_cons_false _ _ .ret [] hnh rfl]
  rfl

theorem match_denoteStmts_materialize_ret_zero (coreIdx : Nat) (st : CoreState) (tVar vVar : VarId) {bid : BufId}
    {outBuf : List ElemVal} (off : Int)
    (ht : st.env.find? tVar = some (.tensor { shape := [0], data := [] }))
    (hv : st.env.find? vVar = some (.view { bufId := bid, offset := off, sizes := [0], strides := [1] }))
    (hub : st.ub.find? bid = none) (hgm : st.gm.find? bid = some outBuf)
    (hnh : st.halted = false) :
    (match denoteStmts st [.bufMaterialize tVar vVar, .ret] with
     | Except.error e => Except.error e
     | Except.ok ⟨_, _, _, _, reads, writes, _⟩ => Except.ok ({ coreIdx := coreIdx, reads := reads, writes := writes } : CoreEffect)) =
    .ok { coreIdx := coreIdx, reads := st.reads, writes := st.writes } := by
  rcases st with ⟨env, gm, ub, nxt, r, w, h⟩
  simp only at ht hv hub hgm hnh ⊢
  have h1 : denoteStmt (CoreState.mk env gm ub nxt r w h) (.bufMaterialize tVar vVar) =
      writeMemView "bufferization.materialize_in_destination" (CoreState.mk env gm ub nxt r w h)
        { bufId := bid, offset := off, sizes := [0], strides := [1] } [] true := by
    unfold denoteStmt
    dsimp only [getTensor, getView]
    rw [ht, hv]
  rcases writeMemView_global_zero "bufferization.materialize_in_destination" (CoreState.mk env gm ub nxt r w h)
      hub hgm off true with ⟨gm', _, hmat, _, _, _⟩
  rw [hmat] at h1
  rw [denoteStmts_cons_false (CoreState.mk env gm ub nxt r w h) _ (.bufMaterialize tVar vVar) [.ret] hnh h1]
  rw [denoteStmts_cons_false _ _ .ret [] hnh rfl]
  rfl

theorem denoteStmt_bufMaterialize_global (st : CoreState) (tVar vVar : VarId) {bid : BufId}
    {outBuf : List ElemVal} (off sz : Nat) (vals : List ElemVal)
    (ht : st.env.find? tVar = some (.tensor { shape := [sz], data := vals }))
    (hv : st.env.find? vVar = some (.view { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] }))
    (hub : st.ub.find? bid = none) (hgm : st.gm.find? bid = some outBuf)
    (hlen : vals.length = sz) (hle : off + sz ≤ outBuf.length)
    (hdef : MemRefView.checkNoUndef "bufferization.materialize_in_destination"
      { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } vals = .ok ()) :
    ∃ gm' outBuf',
      denoteStmt st (.bufMaterialize tVar vVar) =
      .ok (CoreState.mk st.env gm' st.ub st.nextAllocId st.reads
        (recordViewWrites { bufId := bid, offset := Int.ofNat off, sizes := [sz], strides := [1] } vals st.writes)
        st.halted) ∧
      gm'.find? bid = some outBuf' ∧ outBuf'.length = outBuf.length ∧
      (∀ b, b ≠ bid → gm'.find? b = st.gm.find? b) := by
  rcases st with ⟨env, gm, ub, nxt, r, w, h⟩
  simp only at ht hv hub hgm ⊢
  rcases writeMemView_global_unit_stride "bufferization.materialize_in_destination" (CoreState.mk env gm ub nxt r w h)
      hub hgm off sz vals hlen hle hdef with ⟨gm', outBuf', hmat, h1, h2, h3⟩
  refine ⟨gm', outBuf', ?_, h1, h2, h3⟩
  unfold denoteStmt
  dsimp only [getTensor, getView]
  rw [ht, hv]
  exact hmat

theorem denoteStmt_bufMaterialize_global_zero (st : CoreState) (tVar vVar : VarId) {bid : BufId}
    {outBuf : List ElemVal} (off : Int)
    (ht : st.env.find? tVar = some (.tensor { shape := [0], data := [] }))
    (hv : st.env.find? vVar = some (.view { bufId := bid, offset := off, sizes := [0], strides := [1] }))
    (hub : st.ub.find? bid = none) (hgm : st.gm.find? bid = some outBuf) :
    ∃ gm' outBuf',
      denoteStmt st (.bufMaterialize tVar vVar) =
      .ok (CoreState.mk st.env gm' st.ub st.nextAllocId st.reads st.writes st.halted) ∧
      gm'.find? bid = some outBuf' ∧ outBuf'.length = outBuf.length ∧
      (∀ b, b ≠ bid → gm'.find? b = st.gm.find? b) := by
  rcases st with ⟨env, gm, ub, nxt, r, w, h⟩
  simp only at ht hv hub hgm ⊢
  rcases writeMemView_global_zero "bufferization.materialize_in_destination" (CoreState.mk env gm ub nxt r w h)
      hub hgm off true with ⟨gm', outBuf', hmat, h1, h2, h3⟩
  refine ⟨gm', outBuf', ?_, h1, h2, h3⟩
  unfold denoteStmt
  dsimp only [getTensor, getView]
  rw [ht, hv]
  exact hmat

/-! ## `padTile4` Unified Sub-Tile Algebraic Helpers -/

def padTile4 (vals : List ElemVal) : List ElemVal :=
  vals ++ List.replicate (4 - vals.length) ElemVal.undef

theorem padTile4_length {vals : List ElemVal} (h : vals.length ≤ 4) : (padTile4 vals).length = 4 := by
  simp [padTile4]
  omega

theorem padTile4_nil : padTile4 [] = List.replicate 4 ElemVal.undef := rfl

private theorem list_len_le_4_cases {α : Type} {xs : List α} (h : xs.length ≤ 4) :
    xs = [] ∨ (∃ a0, xs = [a0]) ∨ (∃ a0 a1, xs = [a0, a1]) ∨
    (∃ a0 a1 a2, xs = [a0, a1, a2]) ∨ (∃ a0 a1 a2 a3, xs = [a0, a1, a2, a3]) := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨a0, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a0, a1, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a0, a1, a2, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a0, a1, a2, a3, rfl⟩)))
  · simp at h

theorem writeSliceAux_ub4 (bid : BufId) (vals : List ElemVal) (h : vals.length ≤ 4) :
    MemRefView.writeSliceAux { bufId := bid, offset := 0, sizes := [vals.length], strides := [1] }
      vals vals.length (List.replicate 4 ElemVal.undef) = padTile4 vals := by
  rcases list_len_le_4_cases h with rfl | ⟨a0, rfl⟩ | ⟨a0, a1, rfl⟩ | ⟨a0, a1, a2, rfl⟩ | ⟨a0, a1, a2, a3, rfl⟩ <;> rfl

theorem denoteStmt_memrefCopy_gm_to_ub4_pad (st : CoreState) (srcVar dstVar : VarId)
    {srcBid ubBid : BufId} {xs : List FVal} (off sz : Nat)
    (hsrc : st.env.find? srcVar = some (.view { bufId := srcBid, offset := Int.ofNat off, sizes := [sz], strides := [1] }))
    (hdst : st.env.find? dstVar = some (.view { bufId := ubBid, offset := 0, sizes := [sz], strides := [1] }))
    (hubSrc : st.ub.find? srcBid = none)
    (hgmSrc : st.gm.find? srcBid = some (xs.map ElemVal.f32))
    (hubDst : st.ub.find? ubBid = some (List.replicate 4 ElemVal.undef))
    (hle : off + sz ≤ xs.length) (hsz : sz ≤ 4) :
    denoteStmt st (.memrefCopy srcVar dstVar) =
      .ok (CoreState.mk st.env st.gm
        (st.ub.update ubBid (padTile4 (((xs.drop off).take sz).map ElemVal.f32)))
        st.nextAllocId
        (st.reads ++ ({ bufId := srcBid, offset := Int.ofNat off, sizes := [sz], strides := [1] } : MemRefView).addrs1D)
        st.writes st.halted) := by
  have hcopy := denoteStmt_memrefCopy_gm_to_ub4 st srcVar dstVar off sz hsrc hdst hubSrc hgmSrc hubDst hle hsz
  have hlen : (((xs.drop off).take sz).map ElemVal.f32).length = sz := by
    simp [List.length_take, List.length_drop]; omega
  have hw := writeSliceAux_ub4 ubBid (((xs.drop off).take sz).map ElemVal.f32) (by omega)
  simp only [hlen] at hw
  rw [hw] at hcopy
  exact hcopy

theorem denoteStmt_bufToTensor_ub4 (st : CoreState) (dst src : VarId) {ubBid : BufId} {buf : List ElemVal}
    (hsrc : st.env.find? src = some (.view { bufId := ubBid, offset := 0, sizes := [4], strides := [1] }))
    (hub : st.ub.find? ubBid = some buf) (hlen : buf.length = 4) :
    denoteStmt st (.bufToTensor dst src) =
      .ok (CoreState.mk (st.env.set dst (.tensor { shape := [4], data := buf }))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, r, w, halted⟩
  simp only at hsrc hub ⊢
  unfold denoteStmt
  dsimp only [getView]
  rw [hsrc]
  have h0eq : ({ bufId := ubBid, offset := 0, sizes := [4], strides := [1] } : MemRefView) =
      { bufId := ubBid, offset := Int.ofNat 0, sizes := [4], strides := [1] } := rfl
  dsimp only [readMemView, MemRefView.readSlice1D]
  rw [hub, h0eq]
  rw [checkViewBounds1D_unit_stride "bufferization.to_tensor" ub hub 0 4 (by simp [hlen])]
  dsimp only [Bind.bind, Except.bind, MemRefView.size1D, MemRefView.stride1D, BEq.beq]
  simp [hlen]

theorem mapF32Tensor1_padTile4 (f : FVal → FVal) (xs : List FVal) (h : xs.length ≤ 4) :
    mapF32Tensor1 f { shape := [4], data := padTile4 (xs.map ElemVal.f32) } =
    .ok { shape := [4], data := padTile4 ((xs.map f).map ElemVal.f32) } := by
  rcases list_len_le_4_cases h with rfl | ⟨a0, rfl⟩ | ⟨a0, a1, rfl⟩ | ⟨a0, a1, a2, rfl⟩ | ⟨a0, a1, a2, a3, rfl⟩ <;> rfl

theorem mapF32Tensor2_padTile4 (f : FVal → FVal → FVal) (xs ys : List FVal)
    (hl : xs.length = ys.length) (h4 : xs.length ≤ 4) :
    mapF32Tensor2 f
      { shape := [4], data := padTile4 (xs.map ElemVal.f32) }
      { shape := [4], data := padTile4 (ys.map ElemVal.f32) } =
    .ok { shape := [4], data := padTile4 ((List.zipWith f xs ys).map ElemVal.f32) } := by
  rcases list_len_le_4_cases h4 with rfl | ⟨a0, rfl⟩ | ⟨a0, a1, rfl⟩ | ⟨a0, a1, a2, rfl⟩ | ⟨a0, a1, a2, a3, rfl⟩ <;>
    rcases list_len_le_4_cases (by omega : ys.length ≤ 4) with rfl | ⟨b0, rfl⟩ | ⟨b0, b1, rfl⟩ | ⟨b0, b1, b2, rfl⟩ | ⟨b0, b1, b2, b3, rfl⟩ <;>
    simp at hl <;> rfl

theorem mapF32Tensor2_padTile4_fillRight (f : FVal → FVal → FVal) (c : FVal)
    (xs : List FVal) (h4 : xs.length ≤ 4) :
    mapF32Tensor2 f
      { shape := [4], data := padTile4 (xs.map ElemVal.f32) }
      { shape := [4], data := List.replicate 4 (ElemVal.f32 c) } =
    .ok { shape := [4], data := padTile4 ((xs.map (fun x => f x c)).map ElemVal.f32) } := by
  rcases list_len_le_4_cases h4 with rfl | ⟨a0, rfl⟩ | ⟨a0, a1, rfl⟩ | ⟨a0, a1, a2, rfl⟩ | ⟨a0, a1, a2, a3, rfl⟩ <;> rfl

theorem mapF32Tensor2_padTile4_fillLeft (f : FVal → FVal → FVal) (c : FVal)
    (xs : List FVal) (h4 : xs.length ≤ 4) :
    mapF32Tensor2 f
      { shape := [4], data := List.replicate 4 (ElemVal.f32 c) }
      { shape := [4], data := padTile4 (xs.map ElemVal.f32) } =
    .ok { shape := [4], data := padTile4 ((xs.map (fun x => f c x)).map ElemVal.f32) } := by
  rcases list_len_le_4_cases h4 with rfl | ⟨a0, rfl⟩ | ⟨a0, a1, rfl⟩ | ⟨a0, a1, a2, rfl⟩ | ⟨a0, a1, a2, a3, rfl⟩ <;> rfl

theorem extractSlice1D_padTile4 (vals : List ElemVal) (h : vals.length ≤ 4) :
    extractSlice1D { shape := [4], data := padTile4 vals } 0 vals.length 1 =
    .ok { shape := [vals.length], data := vals } := by
  unfold extractSlice1D
  have hp : (padTile4 vals).length = 4 := padTile4_length h
  rw [hp]
  simp only [show ¬((0 : Int) < 0) by decide, ↓reduceIte, show ¬((1 : Int) ≠ 1) by decide]
  rw [if_neg (by omega)]
  simp [padTile4]

theorem maxSelect_padTile4 (lo : FVal) (xs : List FVal) (h : xs.length ≤ 4) :
    let t : TensorVal := { shape := [4], data := padTile4 (xs.map ElemVal.f32) }
    let tLo : TensorVal := { shape := [4], data := List.replicate 4 (ElemVal.f32 lo) }
    cmpF32Tensor .ogt t tLo = .ok (xs.map (fun x => some (FVal.cmpOgt x lo)) ++ List.replicate (4 - xs.length) none) ∧
    cmpF32Tensor .une t t = .ok (xs.map (fun x => some (FVal.cmpUne x x)) ++ List.replicate (4 - xs.length) none) ∧
    selectTensor
      (List.zipWith optBoolOr
        (xs.map (fun x => some (FVal.cmpOgt x lo)) ++ List.replicate (4 - xs.length) none)
        (xs.map (fun x => some (FVal.cmpUne x x)) ++ List.replicate (4 - xs.length) none))
      t tLo =
    .ok { shape := [4], data := padTile4 ((xs.map (fun x => FVal.select (FVal.cmpOgt x lo || FVal.cmpUne x x) x lo)).map ElemVal.f32) } := by
  rcases list_len_le_4_cases h with rfl | ⟨a0, rfl⟩ | ⟨a0, a1, rfl⟩ | ⟨a0, a1, a2, rfl⟩ | ⟨a0, a1, a2, a3, rfl⟩ <;>
    exact ⟨rfl, rfl, rfl⟩

theorem minSelect_padTile4 (hi : FVal) (xs : List FVal) (h : xs.length ≤ 4) :
    let t : TensorVal := { shape := [4], data := padTile4 (xs.map ElemVal.f32) }
    let tHi : TensorVal := { shape := [4], data := List.replicate 4 (ElemVal.f32 hi) }
    cmpF32Tensor .olt t tHi = .ok (xs.map (fun x => some (FVal.cmpOlt x hi)) ++ List.replicate (4 - xs.length) none) ∧
    cmpF32Tensor .une t t = .ok (xs.map (fun x => some (FVal.cmpUne x x)) ++ List.replicate (4 - xs.length) none) ∧
    selectTensor
      (List.zipWith optBoolOr
        (xs.map (fun x => some (FVal.cmpOlt x hi)) ++ List.replicate (4 - xs.length) none)
        (xs.map (fun x => some (FVal.cmpUne x x)) ++ List.replicate (4 - xs.length) none))
      t tHi =
    .ok { shape := [4], data := padTile4 ((xs.map (fun x => FVal.select (FVal.cmpOlt x hi || FVal.cmpUne x x) x hi)).map ElemVal.f32) } := by
  rcases list_len_le_4_cases h with rfl | ⟨a0, rfl⟩ | ⟨a0, a1, rfl⟩ | ⟨a0, a1, a2, rfl⟩ | ⟨a0, a1, a2, a3, rfl⟩ <;>
    exact ⟨rfl, rfl, rfl⟩

theorem recordViewWritesAux_mem_addr {v : MemRefView} {vals : List ElemVal} {k : Nat}
    {ws : List (Addr × ElemVal)} {w : Addr × ElemVal}
    {off : Nat} (hv : v.stride1D = 1) (hoff : v.offset = Int.ofNat off)
    (hw : w ∈ recordViewWritesAux v vals k ws) :
    w ∈ ws ∨ (w.1.1 = v.bufId ∧ off ≤ w.1.2 ∧ w.1.2 < off + k) := by
  have hupsert : ∀ (l : List (Addr × ElemVal)) (a : Addr) (x : ElemVal) (u : Addr × ElemVal),
      u ∈ upsertWrite l a x → u ∈ l ∨ u.1 = a := by
    intro l a x u hu
    induction l with
    | nil =>
        simp only [upsertWrite, List.mem_singleton] at hu
        exact Or.inr (congrArg Prod.fst hu)
    | cons hd tl ih =>
        unfold upsertWrite at hu
        split at hu
        · cases hu with
          | head => exact Or.inr rfl
          | tail _ htl => exact Or.inl (List.mem_cons_of_mem hd htl)
        · cases hu with
          | head => exact Or.inl List.mem_cons_self
          | tail _ htl =>
              rcases ih htl with hl | hr
              · exact Or.inl (List.mem_cons_of_mem hd hl)
              · exact Or.inr hr
  induction k generalizing w with
  | zero => exact Or.inl hw
  | succ n ih =>
      unfold recordViewWritesAux at hw
      rcases hupsert _ _ _ w hw with hl | hr
      · rcases ih hl with hws | hrange
        · exact Or.inl hws
        · exact Or.inr ⟨hrange.1, hrange.2.1, Nat.lt_succ_of_lt hrange.2.2⟩
      · right
        have haddr : v.addrAt1D n = Int.ofNat (off + n) := by
          simp [MemRefView.addrAt1D, hv, hoff]
        rw [hr]
        simp only [haddr]
        exact ⟨trivial, Nat.le_add_right off n, Nat.lt_succ_self (off + n)⟩

theorem recordViewWrites_mem_addr {v : MemRefView} {vals : List ElemVal}
    {ws : List (Addr × ElemVal)} {w : Addr × ElemVal}
    {off : Nat} (hv : v.stride1D = 1) (hoff : v.offset = Int.ofNat off)
    (hw : w ∈ recordViewWrites v vals ws) :
    w ∈ ws ∨ (w.1.1 = v.bufId ∧ off ≤ w.1.2 ∧ w.1.2 < off + v.size1D) := by
  unfold recordViewWrites at hw
  exact recordViewWritesAux_mem_addr hv hoff hw

theorem addrs1D_mem_bufId {v : MemRefView} {a : Addr}
    (hv : v.stride1D = 1) (hoff : ∃ off : Nat, v.offset = Int.ofNat off)
    (ha : a ∈ v.addrs1D) : a.1 = v.bufId := by
  rcases addrs1DAux_mem hv hoff ha with ⟨_, _, hb, _, _⟩
  exact hb

theorem writeAddrs_mem_of_writes {e : CoreEffect} {P : Addr → Prop}
    (h : ∀ w ∈ e.writes, P w.1) : ∀ a ∈ e.writeAddrs, P a := by
  intro a ha
  unfold CoreEffect.writeAddrs at ha
  rw [List.mem_map] at ha
  rcases ha with ⟨w, hw, rfl⟩
  exact h w hw

private theorem pairwiseWriteDisjoint_of_key_partition (pxs : List Nat) (g : Nat → CoreEffect)
    (key : Addr → Nat) (hnodup : pxs.Nodup)
    (hkey : ∀ px ∈ pxs, ∀ a ∈ (g px).writeAddrs, key a = px) :
    PairwiseWriteDisjoint (pxs.map g) := by
  induction pxs with
  | nil => exact List.Pairwise.nil
  | cons px rest ih =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hnotmem, hnodup_rest⟩
      refine List.Pairwise.cons ?_ (ih hnodup_rest (fun p hp => hkey p (List.mem_cons_of_mem px hp)))
      intro e' he' a ha1 ha2
      rw [List.mem_map] at he'
      rcases he' with ⟨px', hpx', rfl⟩
      have hk1 : key a = px := hkey px List.mem_cons_self a ha1
      have hk2 : key a = px' := hkey px' (List.mem_cons_of_mem px hpx') a ha2
      have hne : px ≠ px' := fun heq => hnotmem (heq ▸ hpx')
      exact hne (hk1.symm.trans hk2)

theorem separated_1d_of_key_partition (gx : Nat) (f : CoreId → CoreEffect)
    (outBid : BufId) (key : Addr → Nat)
    (hrw : ∀ c ∈ ({ gx := gx, gy := 1, gz := 1 } : GridDim).allCores,
      (∀ a ∈ (f c).reads, a.1 ≠ outBid) ∧
      (∀ a ∈ (f c).writeAddrs, a.1 = outBid ∧ key a = c.px)) :
    separated (({ gx := gx, gy := 1, gz := 1 } : GridDim).allCores.map f) = true := by
  rw [GridDim.allCores_1d, List.map_map]
  have hall : ∀ e ∈ (List.range gx).map (fun px => f { px := px, py := 0, pz := 0 }),
      (∀ a ∈ e.reads, a.1 ≠ outBid) ∧ (∀ a ∈ e.writeAddrs, a.1 = outBid) := by
    intro e he
    rw [List.mem_map] at he
    rcases he with ⟨px, hpx, rfl⟩
    have hc : ({ px := px, py := 0, pz := 0 } : CoreId) ∈ ({ gx := gx, gy := 1, gz := 1 } : GridDim).allCores := by
      rw [GridDim.allCores_1d, List.mem_map]
      exact ⟨px, hpx, rfl⟩
    rcases hrw _ hc with ⟨hr, hw⟩
    exact ⟨hr, fun a ha => (hw a ha).1⟩
  have hpw : PairwiseWriteDisjoint ((List.range gx).map (fun px => f { px := px, py := 0, pz := 0 })) := by
    apply pairwiseWriteDisjoint_of_key_partition (List.range gx) (fun px => f { px := px, py := 0, pz := 0 }) key
      (List.nodup_range)
    intro px hpx a ha
    have hc : ({ px := px, py := 0, pz := 0 } : CoreId) ∈ ({ gx := gx, gy := 1, gz := 1 } : GridDim).allCores := by
      rw [GridDim.allCores_1d, List.mem_map]
      exact ⟨px, hpx, rfl⟩
    exact ((hrw _ hc).2 a ha).2
  exact separated_of_rw_partition hall hpw

theorem separated_1d_of_mod_partition (gx : Nat) (f : CoreId → CoreEffect) (outBid : BufId)
    (hrw : ∀ c ∈ ({ gx := gx, gy := 1, gz := 1 } : GridDim).allCores,
      (∀ a ∈ (f c).reads, a.1 ≠ outBid) ∧
      (∀ a ∈ (f c).writeAddrs, a.1 = outBid ∧ (a.2 / 4) % gx = c.px)) :
    separated (({ gx := gx, gy := 1, gz := 1 } : GridDim).allCores.map f) = true :=
  separated_1d_of_key_partition gx f outBid (fun a => (a.2 / 4) % gx) hrw

/-! ## Statement-Level `padTile4` & `ub4` Execution Lemmas -/

private theorem list_len_eq_4_cases {α : Type} {xs : List α} (h : xs.length = 4) :
    ∃ a0 a1 a2 a3, xs = [a0, a1, a2, a3] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a0, a1, a2, a3, rfl⟩

theorem scfForTrips_zero_mul4 (k : Nat) : scfForTrips 0 (Int.ofNat (4 * k)) 4 = k := by
  unfold scfForTrips
  cases k with
  | zero => rfl
  | succ m =>
      have hcond : (decide ((0 : Int) < Int.ofNat (4 * (m + 1))) && decide ((0 : Int) < 4)) = true := by
        simp
        omega
      rw [if_pos hcond]
      simp
      omega

theorem denoteStmt_cast_sitofp (st : CoreState) (dst src : VarId) {a : Int}
    (hsrc : getInt st.env src = .ok a) :
    denoteStmt st (.cast dst .sitofp src) =
      .ok (CoreState.mk (st.env.set dst (.scalar (.f32 (FVal.ofInt a))))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, r, w, halted⟩
  simp only at hsrc ⊢
  unfold denoteStmt
  dsimp only
  rw [hsrc]

theorem denoteStmt_linalgFillTensor (st : CoreState) (dst val : VarId) (sz : Nat) {fv : FVal}
    (hval : st.env.find? val = some (.scalar (.f32 fv))) :
    denoteStmt st (.linalgFillTensor dst val sz) =
      .ok (CoreState.mk (st.env.set dst (.tensor { shape := [sz], data := List.replicate sz (.f32 fv) }))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, r, w, halted⟩
  simp only at hval ⊢
  unfold denoteStmt
  dsimp only [getFVal]
  rw [hval]

theorem denoteStmt_tensorAbsF_pad4 (st : CoreState) (dst src : VarId) {xs : List FVal}
    (hsrc : st.env.find? src = some (.tensor { shape := [4], data := padTile4 (xs.map ElemVal.f32) }))
    (h4 : xs.length ≤ 4) :
    denoteStmt st (.tensorAbsF dst src) =
      .ok (CoreState.mk (st.env.set dst (.tensor { shape := [4], data := padTile4 ((xs.map FVal.abs).map ElemVal.f32) }))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, r, w, halted⟩
  simp only at hsrc ⊢
  unfold denoteStmt
  dsimp only [getTensor]
  rw [hsrc]
  dsimp only
  rw [mapF32Tensor1_padTile4 FVal.abs xs h4]

theorem denoteStmt_tensorBin_pad4 (st : CoreState) (dst : VarId) (op : TensorBinOp) (l r : VarId)
    {xs ys : List FVal}
    (hl : st.env.find? l = some (.tensor { shape := [4], data := padTile4 (xs.map ElemVal.f32) }))
    (hr : st.env.find? r = some (.tensor { shape := [4], data := padTile4 (ys.map ElemVal.f32) }))
    (hlen : xs.length = ys.length) (h4 : xs.length ≤ 4) :
    denoteStmt st (.tensorBin dst op l r) =
      .ok (CoreState.mk (st.env.set dst (.tensor { shape := [4], data := padTile4 ((List.zipWith (evalTensorBin op) xs ys).map ElemVal.f32) }))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hl hr ⊢
  unfold denoteStmt
  dsimp only [getTensor]
  rw [hl, hr]
  dsimp only
  rw [mapF32Tensor2_padTile4 (evalTensorBin op) xs ys hlen h4]

theorem denoteStmt_tensorBin_pad4_fillRight (st : CoreState) (dst : VarId) (op : TensorBinOp)
    (l r : VarId) {xs : List FVal} {c : FVal}
    (hl : st.env.find? l = some (.tensor { shape := [4], data := padTile4 (xs.map ElemVal.f32) }))
    (hr : st.env.find? r = some (.tensor { shape := [4], data := List.replicate 4 (ElemVal.f32 c) }))
    (h4 : xs.length ≤ 4) :
    denoteStmt st (.tensorBin dst op l r) =
      .ok (CoreState.mk (st.env.set dst (.tensor { shape := [4], data := padTile4 ((xs.map (fun x => evalTensorBin op x c)).map ElemVal.f32) }))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hl hr ⊢
  unfold denoteStmt
  dsimp only [getTensor]
  rw [hl, hr]
  dsimp only
  rw [mapF32Tensor2_padTile4_fillRight (evalTensorBin op) c xs h4]

theorem denoteStmt_tensorBin_pad4_fillLeft (st : CoreState) (dst : VarId) (op : TensorBinOp)
    (l r : VarId) {xs : List FVal} {c : FVal}
    (hl : st.env.find? l = some (.tensor { shape := [4], data := List.replicate 4 (ElemVal.f32 c) }))
    (hr : st.env.find? r = some (.tensor { shape := [4], data := padTile4 (xs.map ElemVal.f32) }))
    (h4 : xs.length ≤ 4) :
    denoteStmt st (.tensorBin dst op l r) =
      .ok (CoreState.mk (st.env.set dst (.tensor { shape := [4], data := padTile4 ((xs.map (fun x => evalTensorBin op c x)).map ElemVal.f32) }))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hl hr ⊢
  unfold denoteStmt
  dsimp only [getTensor]
  rw [hl, hr]
  dsimp only
  rw [mapF32Tensor2_padTile4_fillLeft (evalTensorBin op) c xs h4]

theorem denoteStmt_tensorExtractSlice_pad4 (st : CoreState) (dst src : VarId)
    (offOp szOp : IntOperand) (sz : Nat) {vals : List ElemVal}
    (hsrc : st.env.find? src = some (.tensor { shape := [4], data := padTile4 vals }))
    (hoff : getIntOp st.env offOp = .ok 0)
    (hsz : getIntOp st.env szOp = .ok (Int.ofNat sz))
    (hlen : vals.length = sz) (h4 : sz ≤ 4) :
    denoteStmt st (.tensorExtractSlice dst src offOp szOp 1) =
      .ok (CoreState.mk (st.env.set dst (.tensor { shape := [sz], data := vals }))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hsrc hoff hsz ⊢
  unfold denoteStmt
  dsimp only [getTensor]
  rw [hsrc, hoff, hsz]
  dsimp only
  have hnn : ¬(Int.ofNat sz < 0) := by change ¬((sz : Int) < 0); omega
  have hto : (Int.ofNat sz).toNat = sz := rfl
  rw [if_neg hnn, hto]
  subst hlen
  rw [show (↑(1 : Nat) : Int) = 1 from rfl, extractSlice1D_padTile4 vals h4]

theorem denoteStmt_tensorCmpF_ogt_pad4_fillRight (st : CoreState) (dst l r : VarId)
    {xs : List FVal} {lo : FVal}
    (hl : st.env.find? l = some (.tensor { shape := [4], data := padTile4 (xs.map ElemVal.f32) }))
    (hr : st.env.find? r = some (.tensor { shape := [4], data := List.replicate 4 (ElemVal.f32 lo) }))
    (h4 : xs.length ≤ 4) :
    denoteStmt st (.tensorCmpF dst .ogt l r) =
      .ok (CoreState.mk (st.env.set dst (.boolTensor (xs.map (fun x => some (FVal.cmpOgt x lo)) ++ List.replicate (4 - xs.length) none)))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hl hr ⊢
  unfold denoteStmt
  dsimp only [getTensor]
  rw [hl, hr]
  dsimp only
  rw [(maxSelect_padTile4 lo xs h4).1]

theorem denoteStmt_tensorCmpF_olt_pad4_fillRight (st : CoreState) (dst l r : VarId)
    {xs : List FVal} {hi : FVal}
    (hl : st.env.find? l = some (.tensor { shape := [4], data := padTile4 (xs.map ElemVal.f32) }))
    (hr : st.env.find? r = some (.tensor { shape := [4], data := List.replicate 4 (ElemVal.f32 hi) }))
    (h4 : xs.length ≤ 4) :
    denoteStmt st (.tensorCmpF dst .olt l r) =
      .ok (CoreState.mk (st.env.set dst (.boolTensor (xs.map (fun x => some (FVal.cmpOlt x hi)) ++ List.replicate (4 - xs.length) none)))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hl hr ⊢
  unfold denoteStmt
  dsimp only [getTensor]
  rw [hl, hr]
  dsimp only
  rw [(minSelect_padTile4 hi xs h4).1]

theorem denoteStmt_tensorCmpF_une_pad4 (st : CoreState) (dst v : VarId) {xs : List FVal}
    (hv : st.env.find? v = some (.tensor { shape := [4], data := padTile4 (xs.map ElemVal.f32) }))
    (h4 : xs.length ≤ 4) :
    denoteStmt st (.tensorCmpF dst .une v v) =
      .ok (CoreState.mk (st.env.set dst (.boolTensor (xs.map (fun x => some (FVal.cmpUne x x)) ++ List.replicate (4 - xs.length) none)))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hv ⊢
  unfold denoteStmt
  dsimp only [getTensor]
  rw [hv]
  dsimp only
  rw [(maxSelect_padTile4 FVal.nan xs h4).2.1]

theorem denoteStmt_tensorOri_list (st : CoreState) (dst l r : VarId)
    {a b : List (Option Bool)}
    (hl : st.env.find? l = some (.boolTensor a))
    (hr : st.env.find? r = some (.boolTensor b))
    (hlen : a.length = b.length) :
    denoteStmt st (.tensorOri dst l r) =
      .ok (CoreState.mk (st.env.set dst (.boolTensor (List.zipWith optBoolOr a b)))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hl hr ⊢
  unfold denoteStmt
  dsimp only [getBoolTensor]
  rw [hl, hr]
  dsimp only
  rw [if_neg (by omega)]

theorem denoteStmt_tensorSelect_max_pad4_fillRight (st : CoreState) (dst c t f : VarId)
    {xs : List FVal} {lo : FVal}
    (hc : st.env.find? c = some (.boolTensor (List.zipWith optBoolOr
      (xs.map (fun x => some (FVal.cmpOgt x lo)) ++ List.replicate (4 - xs.length) none)
      (xs.map (fun x => some (FVal.cmpUne x x)) ++ List.replicate (4 - xs.length) none))))
    (ht : st.env.find? t = some (.tensor { shape := [4], data := padTile4 (xs.map ElemVal.f32) }))
    (hf : st.env.find? f = some (.tensor { shape := [4], data := List.replicate 4 (ElemVal.f32 lo) }))
    (h4 : xs.length ≤ 4) :
    denoteStmt st (.tensorSelect dst c t f) =
      .ok (CoreState.mk (st.env.set dst (.tensor { shape := [4], data := padTile4 ((xs.map (fun x => FVal.select (FVal.cmpOgt x lo || FVal.cmpUne x x) x lo)).map ElemVal.f32) }))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hc ht hf ⊢
  unfold denoteStmt
  dsimp only [getBoolTensor, getTensor]
  rw [hc, ht, hf]
  dsimp only
  rw [(maxSelect_padTile4 lo xs h4).2.2]

theorem denoteStmt_tensorSelect_min_pad4_fillRight (st : CoreState) (dst c t f : VarId)
    {xs : List FVal} {hi : FVal}
    (hc : st.env.find? c = some (.boolTensor (List.zipWith optBoolOr
      (xs.map (fun x => some (FVal.cmpOlt x hi)) ++ List.replicate (4 - xs.length) none)
      (xs.map (fun x => some (FVal.cmpUne x x)) ++ List.replicate (4 - xs.length) none))))
    (ht : st.env.find? t = some (.tensor { shape := [4], data := padTile4 (xs.map ElemVal.f32) }))
    (hf : st.env.find? f = some (.tensor { shape := [4], data := List.replicate 4 (ElemVal.f32 hi) }))
    (h4 : xs.length ≤ 4) :
    denoteStmt st (.tensorSelect dst c t f) =
      .ok (CoreState.mk (st.env.set dst (.tensor { shape := [4], data := padTile4 ((xs.map (fun x => FVal.select (FVal.cmpOlt x hi || FVal.cmpUne x x) x hi)).map ElemVal.f32) }))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hc ht hf ⊢
  unfold denoteStmt
  dsimp only [getBoolTensor, getTensor]
  rw [hc, ht, hf]
  dsimp only
  rw [(minSelect_padTile4 hi xs h4).2.2]

theorem denoteStmt_tensorBin_ub4 (st : CoreState) (dst : VarId) (op : TensorBinOp) (l r : VarId)
    {xs ys : List FVal}
    (hl : st.env.find? l = some (.tensor { shape := [4], data := xs.map ElemVal.f32 }))
    (hr : st.env.find? r = some (.tensor { shape := [4], data := ys.map ElemVal.f32 }))
    (hx : xs.length = 4) (hy : ys.length = 4) :
    denoteStmt st (.tensorBin dst op l r) =
      .ok (CoreState.mk (st.env.set dst (.tensor { shape := [4], data := (List.zipWith (evalTensorBin op) xs ys).map ElemVal.f32 }))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases list_len_eq_4_cases hx with ⟨a0, a1, a2, a3, rfl⟩
  rcases list_len_eq_4_cases hy with ⟨b0, b1, b2, b3, rfl⟩
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hl hr ⊢
  unfold denoteStmt
  dsimp only [getTensor]
  rw [hl, hr]
  rfl

theorem maxSelect_ub4 (xs ys : List FVal) (hx : xs.length = 4) (hy : ys.length = 4) :
    let tx : TensorVal := { shape := [4], data := xs.map ElemVal.f32 }
    let ty : TensorVal := { shape := [4], data := ys.map ElemVal.f32 }
    cmpF32Tensor .ogt tx ty = .ok (List.zipWith (fun x y => some (FVal.cmpOgt x y)) xs ys) ∧
    cmpF32Tensor .une tx tx = .ok (xs.map (fun x => some (FVal.cmpUne x x))) ∧
    selectTensor
      (List.zipWith optBoolOr
        (List.zipWith (fun x y => some (FVal.cmpOgt x y)) xs ys)
        (xs.map (fun x => some (FVal.cmpUne x x))))
      tx ty =
    .ok { shape := [4], data := (List.zipWith (fun x y => FVal.select (FVal.cmpOgt x y || FVal.cmpUne x x) x y) xs ys).map ElemVal.f32 } := by
  rcases list_len_eq_4_cases hx with ⟨a0, a1, a2, a3, rfl⟩
  rcases list_len_eq_4_cases hy with ⟨b0, b1, b2, b3, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

theorem denoteStmt_tensorCmpF_ogt_ub4 (st : CoreState) (dst l r : VarId) {xs ys : List FVal}
    (hl : st.env.find? l = some (.tensor { shape := [4], data := xs.map ElemVal.f32 }))
    (hr : st.env.find? r = some (.tensor { shape := [4], data := ys.map ElemVal.f32 }))
    (hx : xs.length = 4) (hy : ys.length = 4) :
    denoteStmt st (.tensorCmpF dst .ogt l r) =
      .ok (CoreState.mk (st.env.set dst (.boolTensor (List.zipWith (fun x y => some (FVal.cmpOgt x y)) xs ys)))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hl hr ⊢
  unfold denoteStmt
  dsimp only [getTensor]
  rw [hl, hr]
  dsimp only
  rw [(maxSelect_ub4 xs ys hx hy).1]

theorem denoteStmt_tensorCmpF_une_ub4 (st : CoreState) (dst v : VarId) {xs : List FVal}
    (hv : st.env.find? v = some (.tensor { shape := [4], data := xs.map ElemVal.f32 }))
    (hx : xs.length = 4) :
    denoteStmt st (.tensorCmpF dst .une v v) =
      .ok (CoreState.mk (st.env.set dst (.boolTensor (xs.map (fun x => some (FVal.cmpUne x x)))))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hv ⊢
  unfold denoteStmt
  dsimp only [getTensor]
  rw [hv]
  dsimp only
  rw [(maxSelect_ub4 xs xs hx hx).2.1]

theorem denoteStmt_tensorSelect_max_ub4 (st : CoreState) (dst c t f : VarId) {xs ys : List FVal}
    (hc : st.env.find? c = some (.boolTensor (List.zipWith optBoolOr
      (List.zipWith (fun x y => some (FVal.cmpOgt x y)) xs ys)
      (xs.map (fun x => some (FVal.cmpUne x x))))))
    (ht : st.env.find? t = some (.tensor { shape := [4], data := xs.map ElemVal.f32 }))
    (hf : st.env.find? f = some (.tensor { shape := [4], data := ys.map ElemVal.f32 }))
    (hx : xs.length = 4) (hy : ys.length = 4) :
    denoteStmt st (.tensorSelect dst c t f) =
      .ok (CoreState.mk (st.env.set dst (.tensor { shape := [4], data := (List.zipWith (fun x y => FVal.select (FVal.cmpOgt x y || FVal.cmpUne x x) x y) xs ys).map ElemVal.f32 }))
        st.gm st.ub st.nextAllocId st.reads st.writes st.halted) := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  simp only at hc ht hf ⊢
  unfold denoteStmt
  dsimp only [getBoolTensor, getTensor]
  rw [hc, ht, hf]
  dsimp only
  rw [(maxSelect_ub4 xs ys hx hy).2.2]

namespace Env

theorem find?_set_self (env : Env) (k : VarId) (v : SSAVal) :
    (env.set k v).find? k = some v := by
  simp [Env.set, Env.find?]

theorem find?_set_ne (env : Env) {k k' : VarId} (v : SSAVal) (hne : k ≠ k') :
    (env.set k v).find? k' = env.find? k' := by
  have hb : (k == k') = false := beq_false_of_ne hne
  simp [Env.set, Env.find?, hb]

end Env

theorem denoteStmts_clampMaxSelect_pad4 (st : CoreState)
    (c1 c2 c3 outVar tVar loVar : VarId)
    {xs : List FVal} {lo : FVal} (rest : List Stmt)
    (ht : st.env.find? tVar = some (.tensor { shape := [4], data := padTile4 (xs.map ElemVal.f32) }))
    (hlo : st.env.find? loVar = some (.tensor { shape := [4], data := List.replicate 4 (ElemVal.f32 lo) }))
    (h4 : xs.length ≤ 4) (hnh : st.halted = false)
    (h1t : c1 ≠ tVar) (h1l : c1 ≠ loVar)
    (h21 : c2 ≠ c1) (h2t : c2 ≠ tVar) (h2l : c2 ≠ loVar)
    (h3t : c3 ≠ tVar) (h3l : c3 ≠ loVar) :
    denoteStmts st
      (.tensorCmpF c1 .ogt tVar loVar ::
       .tensorCmpF c2 .une tVar tVar ::
       .tensorOri c3 c1 c2 ::
       .tensorSelect outVar c3 tVar loVar :: rest) =
    denoteStmts
      (CoreState.mk
        ((((st.env.set c1 (.boolTensor (xs.map (fun x => some (FVal.cmpOgt x lo)) ++ List.replicate (4 - xs.length) none))).set
            c2 (.boolTensor (xs.map (fun x => some (FVal.cmpUne x x)) ++ List.replicate (4 - xs.length) none))).set
            c3 (.boolTensor (List.zipWith optBoolOr
              (xs.map (fun x => some (FVal.cmpOgt x lo)) ++ List.replicate (4 - xs.length) none)
              (xs.map (fun x => some (FVal.cmpUne x x)) ++ List.replicate (4 - xs.length) none)))).set
            outVar (.tensor { shape := [4], data := padTile4 ((xs.map (fun x => FVal.select (FVal.cmpOgt x lo || FVal.cmpUne x x) x lo)).map ElemVal.f32) }))
        st.gm st.ub st.nextAllocId st.reads st.writes false) rest := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  subst hnh
  simp only at ht hlo ⊢
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorCmpF_ogt_pad4_fillRight _ c1 tVar loVar ht hlo h4)]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorCmpF_une_pad4 _ c2 tVar (by rw [Env.find?_set_ne _ _ h1t]; exact ht) h4)]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorOri_list _ c3 c1 c2
    (by rw [Env.find?_set_ne _ _ h21, Env.find?_set_self]) (Env.find?_set_self _ _ _) (by simp))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorSelect_max_pad4_fillRight _ outVar c3 tVar loVar
    (Env.find?_set_self _ _ _)
    (by rw [Env.find?_set_ne _ _ h3t, Env.find?_set_ne _ _ h2t, Env.find?_set_ne _ _ h1t]; exact ht)
    (by rw [Env.find?_set_ne _ _ h3l, Env.find?_set_ne _ _ h2l, Env.find?_set_ne _ _ h1l]; exact hlo)
    h4)]

theorem denoteStmts_clampMinSelect_pad4 (st : CoreState)
    (c1 c2 c3 outVar tVar hiVar : VarId)
    {xs : List FVal} {hi : FVal} (rest : List Stmt)
    (ht : st.env.find? tVar = some (.tensor { shape := [4], data := padTile4 (xs.map ElemVal.f32) }))
    (hhi : st.env.find? hiVar = some (.tensor { shape := [4], data := List.replicate 4 (ElemVal.f32 hi) }))
    (h4 : xs.length ≤ 4) (hnh : st.halted = false)
    (h1t : c1 ≠ tVar) (h1h : c1 ≠ hiVar)
    (h21 : c2 ≠ c1) (h2t : c2 ≠ tVar) (h2h : c2 ≠ hiVar)
    (h3t : c3 ≠ tVar) (h3h : c3 ≠ hiVar) :
    denoteStmts st
      (.tensorCmpF c1 .olt tVar hiVar ::
       .tensorCmpF c2 .une tVar tVar ::
       .tensorOri c3 c1 c2 ::
       .tensorSelect outVar c3 tVar hiVar :: rest) =
    denoteStmts
      (CoreState.mk
        ((((st.env.set c1 (.boolTensor (xs.map (fun x => some (FVal.cmpOlt x hi)) ++ List.replicate (4 - xs.length) none))).set
            c2 (.boolTensor (xs.map (fun x => some (FVal.cmpUne x x)) ++ List.replicate (4 - xs.length) none))).set
            c3 (.boolTensor (List.zipWith optBoolOr
              (xs.map (fun x => some (FVal.cmpOlt x hi)) ++ List.replicate (4 - xs.length) none)
              (xs.map (fun x => some (FVal.cmpUne x x)) ++ List.replicate (4 - xs.length) none)))).set
            outVar (.tensor { shape := [4], data := padTile4 ((xs.map (fun x => FVal.select (FVal.cmpOlt x hi || FVal.cmpUne x x) x hi)).map ElemVal.f32) }))
        st.gm st.ub st.nextAllocId st.reads st.writes false) rest := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  subst hnh
  simp only at ht hhi ⊢
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorCmpF_olt_pad4_fillRight _ c1 tVar hiVar ht hhi h4)]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorCmpF_une_pad4 _ c2 tVar (by rw [Env.find?_set_ne _ _ h1t]; exact ht) h4)]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorOri_list _ c3 c1 c2
    (by rw [Env.find?_set_ne _ _ h21, Env.find?_set_self]) (Env.find?_set_self _ _ _) (by simp))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorSelect_min_pad4_fillRight _ outVar c3 tVar hiVar
    (Env.find?_set_self _ _ _)
    (by rw [Env.find?_set_ne _ _ h3t, Env.find?_set_ne _ _ h2t, Env.find?_set_ne _ _ h1t]; exact ht)
    (by rw [Env.find?_set_ne _ _ h3h, Env.find?_set_ne _ _ h2h, Env.find?_set_ne _ _ h1h]; exact hhi)
    h4)]

theorem denoteStmts_maxSelect_ub4 (st : CoreState)
    (c1 c2 c3 outVar tVar accVar : VarId)
    {xs ys : List FVal} (rest : List Stmt)
    (ht : st.env.find? tVar = some (.tensor { shape := [4], data := xs.map ElemVal.f32 }))
    (hacc : st.env.find? accVar = some (.tensor { shape := [4], data := ys.map ElemVal.f32 }))
    (hx : xs.length = 4) (hy : ys.length = 4) (hnh : st.halted = false)
    (h1t : c1 ≠ tVar) (h1a : c1 ≠ accVar)
    (h21 : c2 ≠ c1) (h2t : c2 ≠ tVar) (h2a : c2 ≠ accVar)
    (h3t : c3 ≠ tVar) (h3a : c3 ≠ accVar) :
    denoteStmts st
      (.tensorCmpF c1 .ogt tVar accVar ::
       .tensorCmpF c2 .une tVar tVar ::
       .tensorOri c3 c1 c2 ::
       .tensorSelect outVar c3 tVar accVar :: rest) =
    denoteStmts
      (CoreState.mk
        ((((st.env.set c1 (.boolTensor (List.zipWith (fun x y => some (FVal.cmpOgt x y)) xs ys))).set
            c2 (.boolTensor (xs.map (fun x => some (FVal.cmpUne x x))))).set
            c3 (.boolTensor (List.zipWith optBoolOr
              (List.zipWith (fun x y => some (FVal.cmpOgt x y)) xs ys)
              (xs.map (fun x => some (FVal.cmpUne x x)))))).set
            outVar (.tensor { shape := [4], data := (List.zipWith (fun x y => FVal.select (FVal.cmpOgt x y || FVal.cmpUne x x) x y) xs ys).map ElemVal.f32 }))
        st.gm st.ub st.nextAllocId st.reads st.writes false) rest := by
  rcases st with ⟨env, gm, ub, nxt, rd, wr, halted⟩
  subst hnh
  simp only at ht hacc ⊢
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorCmpF_ogt_ub4 _ c1 tVar accVar ht hacc hx hy)]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorCmpF_une_ub4 _ c2 tVar (by rw [Env.find?_set_ne _ _ h1t]; exact ht) hx)]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorOri_list _ c3 c1 c2
    (by rw [Env.find?_set_ne _ _ h21, Env.find?_set_self]) (Env.find?_set_self _ _ _) (by simp [hx, hy]))]
  rw [denoteStmts_cons_false _ _ _ _ rfl (denoteStmt_tensorSelect_max_ub4 _ outVar c3 tVar accVar
    (Env.find?_set_self _ _ _)
    (by rw [Env.find?_set_ne _ _ h3t, Env.find?_set_ne _ _ h2t, Env.find?_set_ne _ _ h1t]; exact ht)
    (by rw [Env.find?_set_ne _ _ h3a, Env.find?_set_ne _ _ h2a, Env.find?_set_ne _ _ h1a]; exact hacc)
    hx hy)]

end LinalgVerify
