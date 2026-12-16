import NativeOctonionSampling
import NativeCubicObstruction

/-! The cubic obstruction for arbitrary eight-coordinate real labels. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeOctonion
open NativeSampling (Sampling nonneg_one)
universe u
variable {Ω : Type u} (S : Sampling Ω) (label : Ω → Horizontal)

theorem no_real (hl : ∀ x, IsReal (label x)) : ¬ RealReproduction S label :=
  fun h => NativeCubicObstruction.no_cubic S (fun _ => 1)
    (fun x => normSq (label x)) (fun x => (label x).1)
    (fun _ => nonneg_one) (fun x => normSq_nonneg _ (hl x)) (cubic_tests S label h)

theorem no_full (hl : ∀ x, IsReal (label x)) : ¬ FullReproduction S label :=
  fun h => no_real S label hl (real_of_full S label h)

end Concise.NativeOctonion
