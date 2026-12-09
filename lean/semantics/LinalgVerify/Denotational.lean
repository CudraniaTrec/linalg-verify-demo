/-
  Unified concurrency-aware denotational semantics for the MLIR Linalg + Huawei Ascend subset.
  Models each AI Core's private UB (`memref.alloc`) and tensor SSA values with explicit `.undef`
  propagation, tracks global-memory read/write footprints (`CoreEffect`), enforces `separated`
  across the launch grid (`GridDim`), merges disjoint writes (`mergeEffects`), and defines
  equivalence / counterexample predicates across kernels.
-/

import LinalgVerify.Syntax
import LinalgVerify.Memory

namespace LinalgVerify

inductive SSAVal where
  | scalar (v : ElemVal)
  | view (v : MemRefView)
  | tensor (t : TensorVal)
  | boolTensor (bs : List (Option Bool))
  deriving Repr, DecidableEq

abbrev Env := List (VarId × SSAVal)

namespace Env

def find? (env : Env) (k : VarId) : Option SSAVal :=
  match env with
  | [] => none
  | (n, v) :: rest => if n == k then some v else find? rest k

def set (env : Env) (k : VarId) (v : SSAVal) : Env :=
  (k, v) :: env

end Env

/-- Per-core execution state separating shared Global Memory (`gm`) from private UB (`ub`). -/
structure CoreState where
  env : Env
  gm : BufferStore
  ub : BufferStore := []
  nextAllocId : Nat := 0
  reads : List Addr := []
  writes : List (Addr × ElemVal) := []
  halted : Bool := false
  deriving Repr

def getInt (env : Env) (k : VarId) : Except VerifyError Int :=
  match env.find? k with
  | some (.scalar (.i32 n)) => .ok n
  | some (.scalar (.i64 n)) => .ok n
  | some (.scalar (.idx n)) => .ok n
  | some (.scalar .undef) => .error (.uninitializedAccess "scalar.int" k 0)
  | some _ => .error (.typeMismatch s!"expected int/index for {k}")
  | none => .error (.unknownVar k)

def getIntOp (env : Env) : IntOperand → Except VerifyError Int
  | .lit n => .ok n
  | .var id => getInt env id

def getFVal (env : Env) (k : VarId) : Except VerifyError FVal :=
  match env.find? k with
  | some (.scalar (.f32 v)) => .ok v
  | some (.scalar .undef) => .error (.uninitializedAccess "scalar.f32" k 0)
  | some _ => .error (.typeMismatch s!"expected f32 for {k}")
  | none => .error (.unknownVar k)

def getBool (env : Env) (k : VarId) : Except VerifyError Bool :=
  match env.find? k with
  | some (.scalar (.bool b)) => .ok b
  | some (.scalar .undef) => .error (.uninitializedAccess "scalar.bool" k 0)
  | some _ => .error (.typeMismatch s!"expected i1 bool for {k}")
  | none => .error (.unknownVar k)

def getView (env : Env) (k : VarId) : Except VerifyError MemRefView :=
  match env.find? k with
  | some (.view v) => .ok v
  | some _ => .error (.typeMismatch s!"expected memref view for {k}")
  | none => .error (.unknownVar k)

def getTensor (env : Env) (k : VarId) : Except VerifyError TensorVal :=
  match env.find? k with
  | some (.tensor t) => .ok t
  | some _ => .error (.typeMismatch s!"expected tensor for {k}")
  | none => .error (.unknownVar k)

def getBoolTensor (env : Env) (k : VarId) : Except VerifyError (List (Option Bool)) :=
  match env.find? k with
  | some (.boolTensor bs) => .ok bs
  | some _ => .error (.typeMismatch s!"expected i1 tensor for {k}")
  | none => .error (.unknownVar k)

def evalScalarBin (op : ScalarBinOp) (a b : Int) : Int :=
  match op with
  | .addi => a + b
  | .subi => a - b
  | .muli => a * b
  | .minsi => if a ≤ b then a else b
  | .maxsi => if a ≥ b then a else b

def mapF32Tensor1 (f : FVal → FVal) (t : TensorVal) : Except VerifyError TensorVal :=
  let rec go : List ElemVal → Except VerifyError (List ElemVal)
    | [] => .ok []
    | .f32 fv :: xs =>
        match go xs with
        | .error e => .error e
        | .ok rest => .ok (.f32 (f fv) :: rest)
    | .undef :: xs =>
        match go xs with
        | .error e => .error e
        | .ok rest => .ok (.undef :: rest)
    | _ :: _ => .error (.typeMismatch "expected f32 element in tensor")
  match go t.data with
  | .error e => .error e
  | .ok xs => .ok { shape := t.shape, data := xs }

def mapF32Tensor2 (f : FVal → FVal → FVal) (a b : TensorVal) : Except VerifyError TensorVal :=
  if a.data.length ≠ b.data.length then
    .error (.shapeMismatch "binary tensor op length mismatch")
  else
    let rec go : List ElemVal → List ElemVal → Except VerifyError (List ElemVal)
      | [], [] => .ok []
      | .f32 fx :: xs, .f32 fy :: ys =>
          match go xs ys with
          | .error e => .error e
          | .ok rest => .ok (.f32 (f fx fy) :: rest)
      | .undef :: xs, _ :: ys =>
          match go xs ys with
          | .error e => .error e
          | .ok rest => .ok (.undef :: rest)
      | _ :: xs, .undef :: ys =>
          match go xs ys with
          | .error e => .error e
          | .ok rest => .ok (.undef :: rest)
      | _, _ => .error (.typeMismatch "expected f32 element in tensor")
    match go a.data b.data with
    | .error e => .error e
    | .ok xs => .ok { shape := a.shape, data := xs }

def cmpF32Tensor (pred : CmpFOp) (a b : TensorVal) : Except VerifyError (List (Option Bool)) :=
  if a.data.length ≠ b.data.length then
    .error (.shapeMismatch "cmpf tensor length mismatch")
  else
    let f : FVal → FVal → Bool := match pred with
      | .ogt => FVal.cmpOgt
      | .olt => FVal.cmpOlt
      | .une => FVal.cmpUne
    let rec go : List ElemVal → List ElemVal → Except VerifyError (List (Option Bool))
      | [], [] => .ok []
      | .f32 fx :: xs, .f32 fy :: ys =>
          match go xs ys with
          | .error e => .error e
          | .ok rest => .ok (some (f fx fy) :: rest)
      | .undef :: xs, _ :: ys =>
          match go xs ys with
          | .error e => .error e
          | .ok rest => .ok (none :: rest)
      | _ :: xs, .undef :: ys =>
          match go xs ys with
          | .error e => .error e
          | .ok rest => .ok (none :: rest)
      | _, _ => .error (.typeMismatch "expected f32 element in cmpf tensor")
    go a.data b.data

def optBoolOr : Option Bool → Option Bool → Option Bool
  | some a, some b => some (a || b)
  | _, _ => none

/-- Lane-wise select preserving `FVal.select` symbolically when both branches are `.f32`. -/
def selectElem : Option Bool → ElemVal → ElemVal → ElemVal
  | none, _, _ => .undef
  | some c, tv, fv =>
      match tv, fv with
      | .f32 t, .f32 f => .f32 (FVal.select c t f)
      | _, _ => if c then tv else fv

def selectTensor (cs : List (Option Bool)) (t f : TensorVal) : Except VerifyError TensorVal :=
  if cs.length ≠ t.data.length || t.data.length ≠ f.data.length then
    .error (.shapeMismatch "select tensor length mismatch")
  else
    let rec go : List (Option Bool) → List ElemVal → List ElemVal → List ElemVal
      | [], _, _ | _, [], _ | _, _, [] => []
      | c :: cr, tv :: tr, fv :: fr => selectElem c tv fv :: go cr tr fr
    .ok { shape := t.shape, data := go cs t.data f.data }

def evalTensorBin (op : TensorBinOp) : FVal → FVal → FVal
  | a, b => match op with
    | .addf => FVal.add a b
    | .subf => FVal.sub a b
    | .mulf => FVal.mul a b
    | .maxnumf => FVal.maxnum a b
    | .minnumf => FVal.minnum a b

def extractSlice1D (t : TensorVal) (off : Int) (len : Nat) (stride : Int) :
    Except VerifyError TensorVal :=
  if off < 0 then
    .error (.outOfBounds "tensor.extract_slice" 999 off t.data.length)
  else if stride ≠ 1 then
    .error (.shapeMismatch "only unit-stride extract_slice supported in Phase 1")
  else if off.toNat + len > t.data.length then
    .error (.outOfBounds "tensor.extract_slice" 999 (off + len) t.data.length)
  else
    let sliced := (t.data.drop off.toNat).take len
    .ok { shape := [len], data := sliced }

def recordViewWritesAux (v : MemRefView) (vals : List ElemVal) :
    Nat → List (Addr × ElemVal) → List (Addr × ElemVal)
  | 0, ws => ws
  | k + 1, ws =>
      let ws' := recordViewWritesAux v vals k ws
      let a : Addr := (v.bufId, (v.addrAt1D k).toNat)
      let val := match vals[k]? with
        | some x => x
        | none => .undef
      upsertWrite ws' a val

def recordViewWrites (v : MemRefView) (vals : List ElemVal) (ws : List (Addr × ElemVal)) :
    List (Addr × ElemVal) :=
  recordViewWritesAux v vals v.size1D ws

/-- Read a MemRefView from core-private UB or shared GM, optionally rejecting `.undef` lanes. -/
def readMemView (op : String) (st : CoreState) (v : MemRefView) (rejectUndef : Bool) :
    Except VerifyError (List ElemVal × CoreState) :=
  let ⟨env, gm, ub, nextAllocId, reads, writes, halted⟩ := st
  match ub.find? v.bufId with
  | some _ =>
      match MemRefView.readSlice1D op ub v with
      | .error e => .error e
      | .ok vals =>
          if rejectUndef then
            match MemRefView.checkNoUndef op v vals with
            | .error e => .error e
            | .ok () => .ok (vals, CoreState.mk env gm ub nextAllocId reads writes halted)
          else
            .ok (vals, CoreState.mk env gm ub nextAllocId reads writes halted)
  | none =>
      match MemRefView.readSlice1D op gm v with
      | .error e => .error e
      | .ok vals =>
          if rejectUndef then
            match MemRefView.checkNoUndef op v vals with
            | .error e => .error e
            | .ok () => .ok (vals, CoreState.mk env gm ub nextAllocId (reads ++ v.addrs1D) writes halted)
          else
            .ok (vals, CoreState.mk env gm ub nextAllocId (reads ++ v.addrs1D) writes halted)

/-- Write a MemRefView to core-private UB or shared GM, forbidding `.undef` escapes to GM. -/
def writeMemView (op : String) (st : CoreState) (v : MemRefView) (vals : List ElemVal)
    (rejectUndefOnGlobal : Bool) : Except VerifyError CoreState :=
  let ⟨env, gm, ub, nextAllocId, reads, writes, halted⟩ := st
  match ub.find? v.bufId with
  | some _ =>
      match MemRefView.writeSlice1D op ub v vals with
      | .error e => .error e
      | .ok ub' => .ok (CoreState.mk env gm ub' nextAllocId reads writes halted)
  | none =>
      if rejectUndefOnGlobal then
        match MemRefView.checkNoUndef op v vals with
        | .error e => .error e
        | .ok () =>
            match MemRefView.writeSlice1D op gm v vals with
            | .error e => .error e
            | .ok gm' =>
                .ok (CoreState.mk env gm' ub nextAllocId reads (recordViewWrites v vals writes) halted)
      else
        match MemRefView.writeSlice1D op gm v vals with
        | .error e => .error e
        | .ok gm' =>
            .ok (CoreState.mk env gm' ub nextAllocId reads (recordViewWrites v vals writes) halted)

def scfForTrips (lb ub step : Int) : Nat :=
  if lb < ub && 0 < step then ((ub - lb - 1) / step).toNat + 1 else 0

def runForTrips (stepOnce : CoreState → Int → Except VerifyError CoreState)
    (curIv step : Int) : Nat → CoreState → Except VerifyError CoreState
  | 0, st => .ok st
  | k + 1, st =>
      let ⟨_, _, _, _, _, _, halted⟩ := st
      if halted then .ok st
      else match stepOnce st curIv with
        | .error e => .error e
        | .ok st' => runForTrips stepOnce (curIv + step) step k st'

mutual

/-- Execute one MLIR Linalg / Ascend statement on `CoreState` (structurally recursive on `scf.if` / `scf.for`). -/
def denoteStmt (st : CoreState) (s : Stmt) : Except VerifyError CoreState :=
  let ⟨env, gm, ubBuf, nextAllocId, reads, writes, halted⟩ := st
  match s with
  | .constInt dst v isIdx =>
      let ev := if isIdx then ElemVal.idx v else ElemVal.i32 v
      .ok (CoreState.mk (env.set dst (.scalar ev)) gm ubBuf nextAllocId reads writes halted)
  | .constF32 dst v =>
      .ok (CoreState.mk (env.set dst (.scalar (.f32 v))) gm ubBuf nextAllocId reads writes halted)
  | .scalarBin dst op l r =>
      match getInt env l, getInt env r with
      | .ok a, .ok b =>
          .ok (CoreState.mk (env.set dst (.scalar (.idx (evalScalarBin op a b)))) gm ubBuf nextAllocId reads writes halted)
      | .error e, _ => .error e
      | _, .error e => .error e
  | .cast dst kind src =>
      match getInt env src with
      | .error e => .error e
      | .ok a =>
          let ev := match kind with
            | .sitofp => ElemVal.f32 (FVal.ofInt a)
            | .extsi | .trunci | .indexCast => ElemVal.idx a
          .ok (CoreState.mk (env.set dst (.scalar ev)) gm ubBuf nextAllocId reads writes halted)
  | .cmpiSlt dst l r =>
      match getInt env l, getInt env r with
      | .ok a, .ok b =>
          .ok (CoreState.mk (env.set dst (.scalar (.bool (decide (a < b))))) gm ubBuf nextAllocId reads writes halted)
      | .error e, _ => .error e
      | _, .error e => .error e
  | .memrefReinterpretCast dst src off size stride =>
      match getView env src, getIntOp env off, getIntOp env stride with
      | .ok v, .ok o, .ok sv =>
          let nv : MemRefView := { bufId := v.bufId, offset := o, sizes := [size], strides := [sv] }
          .ok (CoreState.mk (env.set dst (.view nv)) gm ubBuf nextAllocId reads writes halted)
      | .error e, _, _ => .error e
      | _, .error e, _ => .error e
      | _, _, .error e => .error e
  | .memrefAlloc dst size _isFloat =>
      let bufId : BufId := 1000 + nextAllocId
      let initBuf := List.replicate size ElemVal.undef
      let nv : MemRefView := { bufId := bufId, offset := 0, sizes := [size], strides := [1] }
      .ok (CoreState.mk (env.set dst (.view nv)) gm ((bufId, initBuf) :: ubBuf) (nextAllocId + 1) reads writes halted)
  | .memrefSubview dst src off size stride =>
      match getView env src, getIntOp env off, getIntOp env size with
      | .ok v, .ok o, .ok sz =>
          if sz < 0 then
            .error (.outOfBounds "memref.subview" v.bufId sz 0)
          else
            .ok (CoreState.mk (env.set dst (.view (v.subview1D o sz.toNat stride))) gm ubBuf nextAllocId reads writes halted)
      | .error e, _, _ => .error e
      | _, .error e, _ => .error e
      | _, _, .error e => .error e
  | .memrefCopy src dst =>
      match getView env src, getView env dst with
      | .ok sv, .ok dv =>
          match readMemView "memref.copy(src)" (CoreState.mk env gm ubBuf nextAllocId reads writes halted) sv true with
          | .error e => .error e
          | .ok (vals, st1) => writeMemView "memref.copy(dst)" st1 dv vals true
      | .error e, _ => .error e
      | _, .error e => .error e
  | .bufToTensor dst src =>
      match getView env src with
      | .error e => .error e
      | .ok v =>
          match readMemView "bufferization.to_tensor" (CoreState.mk env gm ubBuf nextAllocId reads writes halted) v false with
          | .error e => .error e
          | .ok (vals, ⟨env1, gm1, ub1, nxt1, r1, w1, h1⟩) =>
              .ok (CoreState.mk (env1.set dst (.tensor { shape := v.sizes, data := vals })) gm1 ub1 nxt1 r1 w1 h1)
  | .tensorEmpty dst size =>
      .ok (CoreState.mk (env.set dst (.tensor { shape := [size], data := List.replicate size .undef })) gm ubBuf nextAllocId reads writes halted)
  | .linalgFillMemRef val srcMem =>
      match getView env srcMem, env.find? val with
      | .ok v, some (.scalar ev) =>
          if ev.isUndef then
            .error (.uninitializedAccess "linalg.fill" v.bufId v.offset)
          else
            writeMemView "linalg.fill" (CoreState.mk env gm ubBuf nextAllocId reads writes halted) v (List.replicate v.size1D ev) true
      | .error e, _ => .error e
      | _, _ => .error (.typeMismatch s!"linalg.fill expected scalar {val}")
  | .linalgFillTensor dst val size =>
      match getFVal env val with
      | .error e => .error e
      | .ok fv =>
          .ok (CoreState.mk (env.set dst (.tensor { shape := [size], data := List.replicate size (.f32 fv) })) gm ubBuf nextAllocId reads writes halted)
  | .tensorBin dst op l r =>
      match getTensor env l, getTensor env r with
      | .ok a, .ok b =>
          match mapF32Tensor2 (evalTensorBin op) a b with
          | .error e => .error e
          | .ok res => .ok (CoreState.mk (env.set dst (.tensor res)) gm ubBuf nextAllocId reads writes halted)
      | .error e, _ => .error e
      | _, .error e => .error e
  | .tensorAbsF dst src =>
      match getTensor env src with
      | .error e => .error e
      | .ok a =>
          match mapF32Tensor1 FVal.abs a with
          | .error e => .error e
          | .ok res => .ok (CoreState.mk (env.set dst (.tensor res)) gm ubBuf nextAllocId reads writes halted)
  | .tensorCmpF dst pred l r =>
      match getTensor env l, getTensor env r with
      | .ok a, .ok b =>
          match cmpF32Tensor pred a b with
          | .error e => .error e
          | .ok bs => .ok (CoreState.mk (env.set dst (.boolTensor bs)) gm ubBuf nextAllocId reads writes halted)
      | .error e, _ => .error e
      | _, .error e => .error e
  | .tensorOri dst l r =>
      match getBoolTensor env l, getBoolTensor env r with
      | .ok a, .ok b =>
          if a.length ≠ b.length then
            .error (.shapeMismatch "arith.ori length mismatch")
          else
            .ok (CoreState.mk (env.set dst (.boolTensor (List.zipWith optBoolOr a b))) gm ubBuf nextAllocId reads writes halted)
      | .error e, _ => .error e
      | _, .error e => .error e
  | .tensorSelect dst cond tVal fVal =>
      match getBoolTensor env cond, getTensor env tVal, getTensor env fVal with
      | .ok cs, .ok t, .ok f =>
          match selectTensor cs t f with
          | .error e => .error e
          | .ok res => .ok (CoreState.mk (env.set dst (.tensor res)) gm ubBuf nextAllocId reads writes halted)
      | .error e, _, _ => .error e
      | _, .error e, _ => .error e
      | _, _, .error e => .error e
  | .scfIf cond body _ =>
      match getBool env cond with
      | .error e => .error e
      | .ok b =>
          if b then
            denoteStmts (CoreState.mk env gm ubBuf nextAllocId reads writes halted) body
          else
            .ok (CoreState.mk env gm ubBuf nextAllocId reads writes halted)
  | .scfFor dst iv lbOp ubOp stepOp iterArg body yieldVar =>
      match getIntOp env lbOp, getIntOp env ubOp, getIntOp env stepOp with
      | .error e, _, _ => .error e
      | _, .error e, _ => .error e
      | _, _, .error e => .error e
      | .ok lb, .ok ubVal, .ok step =>
          if step ≤ 0 then
            .error (.shapeMismatch "scf.for step must be positive")
          else
            let trips := scfForTrips lb ubVal step
            match iterArg with
            | none =>
                let baseSt := CoreState.mk env gm ubBuf nextAllocId reads writes halted
                let stepOnce := fun (cur : CoreState) (curIv : Int) =>
                  let ⟨cEnv, cGm, cUb, cNxt, cR, cW, cH⟩ := cur
                  denoteStmts (CoreState.mk (cEnv.set iv (.scalar (.idx curIv))) cGm cUb cNxt cR cW cH) body
                runForTrips stepOnce lb step trips baseSt
            | some (accVar, initVar) =>
                match env.find? initVar with
                | none => .error (.unknownVar initVar)
                | some initVal =>
                    let initSt := CoreState.mk (env.set accVar initVal) gm ubBuf nextAllocId reads writes halted
                    let stepOnce := fun (cur : CoreState) (curIv : Int) =>
                      let ⟨cEnv, cGm, cUb, cNxt, cR, cW, cH⟩ := cur
                      match denoteStmts (CoreState.mk (cEnv.set iv (.scalar (.idx curIv))) cGm cUb cNxt cR cW cH) body with
                      | .error e => .error e
                      | .ok ⟨bEnv, bGm, bUb, bNxt, bR, bW, bH⟩ =>
                          match yieldVar with
                          | none => .ok (CoreState.mk bEnv bGm bUb bNxt bR bW bH)
                          | some yv =>
                              match bEnv.find? yv with
                              | none => .error (.unknownVar yv)
                              | some yVal =>
                                  .ok (CoreState.mk (bEnv.set accVar yVal) bGm bUb bNxt bR bW bH)
                    match runForTrips stepOnce lb step trips initSt with
                    | .error e => .error e
                    | .ok ⟨fEnv, fGm, fUb, fNxt, fR, fW, fH⟩ =>
                        match dst with
                        | none => .ok (CoreState.mk fEnv fGm fUb fNxt fR fW fH)
                        | some d =>
                            match fEnv.find? accVar with
                            | none => .error (.unknownVar accVar)
                            | some finalAcc =>
                                .ok (CoreState.mk (fEnv.set d finalAcc) fGm fUb fNxt fR fW fH)
  | .tensorExtractSlice dst src off size stride =>
      match getTensor env src, getIntOp env off, getIntOp env size with
      | .ok t, .ok o, .ok sz =>
          if sz < 0 then
            .error (.outOfBounds "tensor.extract_slice" 999 sz t.data.length)
          else
            match extractSlice1D t o sz.toNat stride with
            | .error e => .error e
            | .ok res => .ok (CoreState.mk (env.set dst (.tensor res)) gm ubBuf nextAllocId reads writes halted)
      | .error e, _, _ => .error e
      | _, .error e, _ => .error e
      | _, _, .error e => .error e
  | .bufMaterialize srcTensor dstMem =>
      match getTensor env srcTensor, getView env dstMem with
      | .ok t, .ok dv =>
          writeMemView "bufferization.materialize_in_destination" (CoreState.mk env gm ubBuf nextAllocId reads writes halted) dv t.data true
      | .error e, _ => .error e
      | _, .error e => .error e
  | .ret =>
      .ok (CoreState.mk env gm ubBuf nextAllocId reads writes true)

def denoteStmts (st : CoreState) : List Stmt → Except VerifyError CoreState
  | [] => .ok st
  | s :: rest =>
      let ⟨_, _, _, _, _, _, halted⟩ := st
      if halted then .ok st
      else match denoteStmt st s with
        | .error e => .error e
        | .ok st' => denoteStmts st' rest

end

/-- Single-core denotation: runs `k` from initial global memory `gm0` and returns its `CoreEffect`. -/
def denoteCore (k : KernelFunc) (coreIdx : Nat) (initEnv : Env) (gm0 : BufferStore) :
    Except VerifyError CoreEffect :=
  match denoteStmts (CoreState.mk initEnv gm0 [] 0 [] [] false) k.body with
  | .error e => .error e
  | .ok ⟨_, _, _, _, reads, writes, _⟩ => .ok { coreIdx := coreIdx, reads := reads, writes := writes }

/-- Bind trailing Ascend runtime block coordinates `(pid_x, pid_y, pid_z)` for a launch core. -/
def bindCorePid (baseEnv : Env) (pidX pidY pidZ : VarId) (c : CoreId) : Env :=
  (baseEnv.set pidX (.scalar (.i32 (Int.ofNat c.px))))
    |>.set pidY (.scalar (.i32 (Int.ofNat c.py)))
    |>.set pidZ (.scalar (.i32 (Int.ofNat c.pz)))

def denoteCoresAux (k : KernelFunc) (grid : GridDim) (mkEnv : CoreId → Env)
    (gm0 : BufferStore) : List CoreId → Except VerifyError (List CoreEffect)
  | [] => .ok []
  | c :: rest =>
      match denoteCore k (grid.linearId c) (mkEnv c) gm0 with
      | .error e => .error e
      | .ok eff =>
          match denoteCoresAux k grid mkEnv gm0 rest with
          | .error e => .error e
          | .ok tail => .ok (eff :: tail)

/-- Concurrent multi-core denotation: collects all per-core effects, checks `separated`, and merges writes. -/
def denoteGrid (k : KernelFunc) (grid : GridDim) (mkEnv : CoreId → Env) (gm0 : BufferStore) :
    Except VerifyError BufferStore :=
  match denoteCoresAux k grid mkEnv gm0 grid.allCores with
  | .error e => .error e
  | .ok effects =>
      match findConflict effects with
      | some (p1, p2, addr) => .error (.dataRace p1 p2 addr.1 addr.2)
      | none => .ok (mergeEffects gm0 effects)

abbrev denote := denoteGrid

/-- Extract a single output buffer from concurrent multi-core kernel denotation. -/
def denoteGridOutput (k : KernelFunc) (grid : GridDim) (mkEnv : CoreId → Env)
    (gm0 : BufferStore) (outBufId : BufId) : Except VerifyError (List ElemVal) :=
  match denoteGrid k grid mkEnv gm0 with
  | .error e => .error e
  | .ok gm' =>
      match gm'.find? outBufId with
      | some vals => .ok vals
      | none => .error (.unknownBuffer outBufId)

/-- Single-core specialization of `denoteGridOutput` (`grid = { gx := 1, gy := 1, gz := 1 }`). -/
def denoteOutput (k : KernelFunc) (initEnv : Env) (gm0 : BufferStore) (outBufId : BufId) :
    Except VerifyError (List ElemVal) :=
  denoteGridOutput k { gx := 1, gy := 1, gz := 1 } (fun _ => initEnv) gm0 outBufId

/-- Compare two element lists using IEEE-aware `FVal.equiv` on `f32` and exact equality on ints/undef. -/
def elemEquiv : ElemVal → ElemVal → Prop
  | .f32 a, .f32 b => FVal.equiv a b
  | a, b => a = b

def listEquiv : List ElemVal → List ElemVal → Prop
  | [], [] => True
  | x :: xs, y :: ys => elemEquiv x y ∧ listEquiv xs ys
  | _, _ => False

def listBeq : List ElemVal → List ElemVal → Bool
  | [], [] => true
  | .f32 a :: xs, .f32 b :: ys => FVal.beq a b && listBeq xs ys
  | x :: xs, y :: ys => (x == y) && listBeq xs ys
  | _, _ => false

theorem listBeq_true_iff_listEquiv (xs ys : List ElemVal) :
    listBeq xs ys = true ↔ listEquiv xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys <;> simp [listBeq, listEquiv]
  | cons x xs ih =>
      cases ys with
      | nil => simp [listBeq, listEquiv]
      | cons y ys =>
          cases x <;> cases y <;>
            simp [listBeq, listEquiv, elemEquiv, FVal.beq_true_iff_equiv, ih, Bool.and_eq_true]

/-- Single-core equivalence specification for a pair of kernels on an output buffer. -/
def PairEquivAt (kBefore kAfter : KernelFunc)
    (envB envA : Env) (store0 : BufferStore) (outBufId : BufId) : Prop :=
  ∃ outB outA,
    denoteOutput kBefore envB store0 outBufId = .ok outB ∧
    denoteOutput kAfter envA store0 outBufId = .ok outA ∧
    listEquiv outB outA

/-- Multi-core concurrent equivalence specification for a pair of kernels on an output buffer. -/
def GridPairEquivAt (kBefore kAfter : KernelFunc) (gridB gridA : GridDim)
    (mkEnvB mkEnvA : CoreId → Env) (store0 : BufferStore) (outBufId : BufId) : Prop :=
  ∃ outB outA,
    denoteGridOutput kBefore gridB mkEnvB store0 outBufId = .ok outB ∧
    denoteGridOutput kAfter gridA mkEnvA store0 outBufId = .ok outA ∧
    listEquiv outB outA

/-- Multi-core concurrent counterexample witness where both sides execute safely yet produce unequal outputs. -/
def GridPairCounterexampleAt (kBefore kAfter : KernelFunc) (gridB gridA : GridDim)
    (mkEnvB mkEnvA : CoreId → Env) (store0 : BufferStore) (outBufId : BufId) : Prop :=
  ∃ outB outA,
    denoteGridOutput kBefore gridB mkEnvB store0 outBufId = .ok outB ∧
    denoteGridOutput kAfter gridA mkEnvA store0 outBufId = .ok outA ∧
    ¬ listEquiv outB outA

/-- Concrete counterexample witness where both sides execute safely yet produce unequal outputs. -/
def PairCounterexampleAt (kBefore kAfter : KernelFunc)
    (envB envA : Env) (store0 : BufferStore) (outBufId : BufId) : Prop :=
  ∃ outB outA,
    denoteOutput kBefore envB store0 outBufId = .ok outB ∧
    denoteOutput kAfter envA store0 outBufId = .ok outA ∧
    ¬ listEquiv outB outA

/-- Reference 2D-to-1D strided diagonal extraction specification. -/
def diagSpec (mat : List Int) (rows cols stride outLen : Nat) : List Int :=
  (List.range outLen).map fun i =>
    if i < rows ∧ i < cols then
      let idx := i * (stride + 1)
      match mat[idx]? with
      | some v => v
      | none => 0
    else 0

end LinalgVerify
