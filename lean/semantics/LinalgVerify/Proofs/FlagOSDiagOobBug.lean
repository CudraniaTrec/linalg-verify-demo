/-
  Machine-checked Lean 4 proof for `flagos_ascend_diag_oob_bug` (Huawei Ascend Linalg IR).
  Falsifies unguarded `%c128` diagonal lowering:
    1. `denote_before_diag_safe`: guarded `%16` lowering matches `diagSpec` safely.
    2. `denote_after_oob_caught`: unguarded `%c128` lowering fails in `denoteGridOutput` with
       `.outOfBounds "memref.copy(src)" 2 66 60` (`input0` read address 66 beyond `[0, 60)`).
    3. `unguarded_c128_oob_witness`: arithmetic witness `6 * (10 + 1) ≥ 6 * 10`.
-/

import LinalgVerify.Generated.FlagOSDiagOobBug
import LinalgVerify.DenoteLemmas

namespace LinalgVerify.Proofs.FlagOSDiagOobBug

open LinalgVerify

abbrev beforeKernel : KernelFunc := LinalgVerify.Generated.FlagOSDiagOobBug.beforeKernel
abbrev beforeEnv : Env := LinalgVerify.Generated.FlagOSDiagOobBug.beforeEnv
abbrev beforeGrid : GridDim := LinalgVerify.Generated.FlagOSDiagOobBug.beforeGrid
abbrev afterKernel : KernelFunc := LinalgVerify.Generated.FlagOSDiagOobBug.afterKernel
abbrev afterEnv : Env := LinalgVerify.Generated.FlagOSDiagOobBug.afterEnv
abbrev afterGrid : GridDim := LinalgVerify.Generated.FlagOSDiagOobBug.afterGrid

def diagStore : BufferStore := [
  (0, List.replicate 4 (.i32 0)),
  (1, List.replicate 4 (.i32 0)),
  (2, (List.range 60).map (fun (i : Nat) => .i32 (100 + Int.ofNat i))),
  (3, List.replicate 6 (.i32 0))
]

set_option maxRecDepth 2048 in
theorem denote_before_diag_safe :
    denoteGridOutput beforeKernel beforeGrid (bindCorePid beforeEnv 10 11 12) diagStore 3 =
    .ok ((diagSpec ((List.range 60).map (fun (i : Nat) => 100 + Int.ofNat i)) 6 10 10 6).map .i32) := by
  rfl

set_option maxRecDepth 2048 in
theorem denote_after_oob_caught :
    denoteGridOutput afterKernel afterGrid (bindCorePid afterEnv 10 11 12) diagStore 3 =
    .error (.outOfBounds "memref.copy(src)" 2 66 60) := by
  rfl

theorem unguarded_c128_oob_witness :
    6 * (10 + 1) ≥ 6 * 10 := by
  decide

end LinalgVerify.Proofs.FlagOSDiagOobBug
