/-
  Dual-domain memory model for MLIR `memref` views + `bufferization` + `tensor` slices.
  Unlike pointer-only models, every `MemRefView` explicitly tracks `(bufId, offset, sizes, strides)`
  and validates view bounds on every `memref.copy` and `bufferization.materialize_in_destination`.
-/

import LinalgVerify.Values

namespace LinalgVerify

abbrev BufId := Nat
abbrev VarId := Nat
abbrev Addr := BufId × Nat

inductive VerifyError where
  | unknownVar (id : VarId)
  | unknownBuffer (id : BufId)
  | typeMismatch (msg : String)
  | shapeMismatch (msg : String)
  | outOfBounds (op : String) (bufId : BufId) (addr : Int) (capacity : Nat)
  | uninitializedAccess (op : String) (bufId : BufId) (addr : Int)
  | dataRace (pid1 pid2 : Nat) (bufId : BufId) (addr : Nat)
  deriving Repr, DecidableEq

/-- Launch grid dimensions `(gx, gy, gz)` for multi-core Ascend execution. -/
structure GridDim where
  gx : Nat := 1
  gy : Nat := 1
  gz : Nat := 1
  deriving Repr, DecidableEq

/-- Individual AI Core coordinate `(px, py, pz)` within a launch grid. -/
structure CoreId where
  px : Nat := 0
  py : Nat := 0
  pz : Nat := 0
  deriving Repr, DecidableEq

namespace GridDim

def allCores (g : GridDim) : List CoreId :=
  (List.range g.gx).flatMap fun px =>
    (List.range g.gy).flatMap fun py =>
      (List.range g.gz).map fun pz =>
        { px := px, py := py, pz := pz }

def linearId (g : GridDim) (c : CoreId) : Nat :=
  (c.px * g.gy + c.py) * g.gz + c.pz

end GridDim

/-- Per-core global memory footprint and write set produced by executing one core. -/
structure CoreEffect where
  coreIdx : Nat
  reads : List Addr
  writes : List (Addr × ElemVal)
  deriving Repr, DecidableEq

def upsertWrite : List (Addr × ElemVal) → Addr → ElemVal → List (Addr × ElemVal)
  | [], a, v => [(a, v)]
  | (k, cur) :: rest, a, v =>
      if k == a then (a, v) :: rest else (k, cur) :: upsertWrite rest a v

namespace CoreEffect

def writeAddrs (e : CoreEffect) : List Addr :=
  e.writes.map Prod.fst

end CoreEffect

def findAddrOverlap : List Addr → List Addr → Option Addr
  | [], _ => none
  | x :: xs, ys => if ys.contains x then some x else findAddrOverlap xs ys

/-- Checks write-write (`W1 ∩ W2`), read-write (`R1 ∩ W2`), and write-read (`W1 ∩ R2`) conflicts. -/
def pairConflict (e1 e2 : CoreEffect) : Option Addr :=
  match findAddrOverlap e1.writeAddrs e2.writeAddrs with
  | some a => some a
  | none =>
      match findAddrOverlap e1.reads e2.writeAddrs with
      | some a => some a
      | none => findAddrOverlap e1.writeAddrs e2.reads

def findConflictWith (e : CoreEffect) : List CoreEffect → Option (Nat × Nat × Addr)
  | [] => none
  | e2 :: rest =>
      match pairConflict e e2 with
      | some a => some (e.coreIdx, e2.coreIdx, a)
      | none => findConflictWith e rest

def findConflict : List CoreEffect → Option (Nat × Nat × Addr)
  | [] => none
  | e :: rest =>
      match findConflictWith e rest with
      | some c => some c
      | none => findConflict rest

/-- True iff all pairs of distinct cores have disjoint write-write and read-write footprints. -/
def separated (effects : List CoreEffect) : Bool :=
  (findConflict effects).isNone

/-- View metadata for `memref<...>` / `memref<..., strided<[...], offset: ?>>`. -/
structure MemRefView where
  bufId : BufId
  offset : Int
  sizes : List Nat
  strides : List Int
  deriving Repr, DecidableEq

/-- Backing storage buffers mapping buffer IDs to linear arrays of `ElemVal`. -/
abbrev BufferStore := List (BufId × List ElemVal)

namespace BufferStore

def find? (store : BufferStore) (bufId : BufId) : Option (List ElemVal) :=
  match store with
  | [] => none
  | (k, v) :: rest => if k == bufId then some v else find? rest bufId

def update (store : BufferStore) (bufId : BufId) (vals : List ElemVal) : BufferStore :=
  match store with
  | [] => [(bufId, vals)]
  | (k, v) :: rest => if k == bufId then (k, vals) :: rest else (k, v) :: update rest bufId vals

def setAt (xs : List ElemVal) (idx : Nat) (v : ElemVal) : List ElemVal :=
  match xs, idx with
  | [], _ => []
  | _ :: rest, 0 => v :: rest
  | x :: rest, n + 1 => x :: setAt rest n v

end BufferStore

def applyWrite (store : BufferStore) (w : Addr × ElemVal) : BufferStore :=
  match store.find? w.1.1 with
  | some buf => store.update w.1.1 (BufferStore.setAt buf w.1.2 w.2)
  | none => store

def applyCoreEffect (store : BufferStore) (e : CoreEffect) : BufferStore :=
  e.writes.foldl applyWrite store

def mergeEffects (gm0 : BufferStore) (effects : List CoreEffect) : BufferStore :=
  effects.foldl applyCoreEffect gm0

namespace MemRefView

def size1D (v : MemRefView) : Nat :=
  match v.sizes with
  | n :: _ => n
  | [] => 0

def stride1D (v : MemRefView) : Int :=
  match v.strides with
  | s :: _ => s
  | [] => 1

def addrAt1D (v : MemRefView) (k : Nat) : Int :=
  v.offset + (k : Int) * v.stride1D

def subview1D (v : MemRefView) (subOff : Int) (subSize : Nat) (subStride : Int) : MemRefView :=
  { bufId := v.bufId
  , offset := v.offset + subOff * v.stride1D
  , sizes := [subSize]
  , strides := [subStride * v.stride1D] }

/-- Decidable bounds check over every index `k ∈ [0, size1D v)` against `cap`. -/
def checkIndicesBounds (bufId : BufId) (op : String) (v : MemRefView) (cap : Nat) :
    Nat → Except VerifyError Unit
  | 0 => .ok ()
  | k + 1 => do
      checkIndicesBounds bufId op v cap k
      let addr := v.addrAt1D k
      if 0 ≤ addr then
        let u := addr.toNat
        if u < cap then .ok ()
        else .error (.outOfBounds op bufId addr cap)
      else
        .error (.outOfBounds op bufId addr cap)

def checkViewBounds1D (op : String) (store : BufferStore) (v : MemRefView) :
    Except VerifyError (List ElemVal) :=
  match store.find? v.bufId with
  | none => .error (.unknownBuffer v.bufId)
  | some buf =>
      if v.size1D == 0 then
        .ok buf
      else if v.stride1D == 1 && 0 ≤ v.offset && v.offset.toNat + v.size1D ≤ buf.length then
        .ok buf
      else do
        checkIndicesBounds v.bufId op v buf.length v.size1D
        .ok buf

def readSliceAux (buf : List ElemVal) (v : MemRefView) : Nat → List ElemVal
  | 0 => []
  | k + 1 =>
      let u := (v.addrAt1D k).toNat
      let val := match buf[u]? with
        | some x => x
        | none => .undef
      readSliceAux buf v k ++ [val]

def readSlice1D (op : String) (store : BufferStore) (v : MemRefView) :
    Except VerifyError (List ElemVal) := do
  let buf ← checkViewBounds1D op store v
  if v.offset == 0 && v.stride1D == 1 && v.size1D == buf.length then
    .ok buf
  else
    .ok (readSliceAux buf v v.size1D)

def writeSliceAux (v : MemRefView) (vals : List ElemVal) : Nat → List ElemVal → List ElemVal
  | 0, cur => cur
  | k + 1, cur =>
      let cur' := writeSliceAux v vals k cur
      let u := (v.addrAt1D k).toNat
      let val := match vals[k]? with
        | some x => x
        | none => .undef
      BufferStore.setAt cur' u val

def addrs1DAux (v : MemRefView) : Nat → List Addr
  | 0 => []
  | k + 1 => addrs1DAux v k ++ [(v.bufId, (v.addrAt1D k).toNat)]

def addrs1D (v : MemRefView) : List Addr :=
  addrs1DAux v v.size1D

def checkNoUndefAux (op : String) (v : MemRefView) (idx : Nat) : List ElemVal → Except VerifyError Unit
  | [] => .ok ()
  | x :: xs =>
      if x.isUndef then .error (.uninitializedAccess op v.bufId (v.addrAt1D idx))
      else checkNoUndefAux op v (idx + 1) xs

def checkNoUndef (op : String) (v : MemRefView) (vals : List ElemVal) : Except VerifyError Unit :=
  checkNoUndefAux op v 0 vals

def writeSlice1D (op : String) (store : BufferStore) (v : MemRefView) (vals : List ElemVal) :
    Except VerifyError BufferStore := do
  if vals.length ≠ v.size1D then
    .error (.shapeMismatch s!"{op}: slice length {vals.length} != view size {v.size1D}")
  else
    let buf ← checkViewBounds1D op store v
    if v.offset == 0 && v.stride1D == 1 && v.size1D == buf.length then
      .ok (store.update v.bufId vals)
    else
      .ok (store.update v.bufId (writeSliceAux v vals v.size1D buf))

end MemRefView

end LinalgVerify
