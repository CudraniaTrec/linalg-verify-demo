/-
  Machine-checked Lean 4 proof for `flagos_multicore_race_bug` (Huawei Ascend MLIR Linalg IR).
  Demonstrates both sides on 2 concurrent AI Cores (`grid = [2, 1, 1]`, `N = 6`):
    - `before` (`pid_x * 4`) has disjoint write tiles `[0..4)` and `[4..6)`, returning `.ok`.
    - `after` (`pid_x * 2`) overlaps at `output0[2..4)`, caught by `denoteGridOutput` as `.dataRace 0 1 4 2`.
-/

import LinalgVerify.Generated.FlagOSMulticoreRace
import LinalgVerify.DenoteLemmas

namespace LinalgVerify.Proofs.FlagOSMulticoreRace

open LinalgVerify

abbrev beforeKernel : KernelFunc := LinalgVerify.Generated.FlagOSMulticoreRace.beforeKernel
abbrev afterKernel : KernelFunc := LinalgVerify.Generated.FlagOSMulticoreRace.afterKernel
abbrev beforeEnv : Env := LinalgVerify.Generated.FlagOSMulticoreRace.beforeEnv
abbrev afterEnv : Env := LinalgVerify.Generated.FlagOSMulticoreRace.afterEnv

def mkRaceStore (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : FVal) : BufferStore := [
  (0, List.replicate 4 (.i32 0)),
  (1, List.replicate 4 (.i32 0)),
  (2, [.f32 x0, .f32 x1, .f32 x2, .f32 x3, .f32 x4, .f32 x5]),
  (3, [.f32 y0, .f32 y1, .f32 y2, .f32 y3, .f32 y4, .f32 y5]),
  (4, List.replicate 6 (.f32 FVal.zero))
]

theorem denote_before_2core_safe (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : FVal) :
    denoteGridOutput beforeKernel { gx := 2, gy := 1, gz := 1 }
      (bindCorePid beforeEnv 9 10 11)
      (mkRaceStore x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5) 4
    = .ok [.f32 (FVal.add x0 y0), .f32 (FVal.add x1 y1), .f32 (FVal.add x2 y2),
           .f32 (FVal.add x3 y3), .f32 (FVal.add x4 y4), .f32 (FVal.add x5 y5)] := by
  rfl

theorem denote_after_2core_race_caught (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : FVal) :
    denoteGridOutput afterKernel { gx := 2, gy := 1, gz := 1 }
      (bindCorePid afterEnv 9 10 11)
      (mkRaceStore x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5) 4
    = .error (.dataRace 0 1 4 2) := by
  rfl

end LinalgVerify.Proofs.FlagOSMulticoreRace
