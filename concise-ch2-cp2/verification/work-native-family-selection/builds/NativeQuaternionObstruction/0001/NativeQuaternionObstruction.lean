import NativeQuaternionSampling
import NativeCubicObstruction

/-! Exclusion for the ordered compact Hamilton kernel with at least
two homogeneous coordinates. The two scalar probe equations alone
contradict positivity of the original common sampler. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeQuaternion
open NativeSampling (Sampling)
universe u
variable {Ω : Type u} {m n : Nat}

theorem eval_unique (S : Sampling Ω) {g : Ω → Q} {v w : Q}
    (hv : Evaluates S g v) (hw : Evaluates S g w) : v=w :=
  ext (S.unique hv.1 hw.1) (S.unique hv.2.1 hw.2.1)
    (S.unique hv.2.2.1 hw.2.2.1) (S.unique hv.2.2.2 hw.2.2.2)

theorem real_of_full (S : Sampling Ω) (sample : Ω → Vec m)
    (h : FullReproduction S sample) : RealReproduction S sample := h.toReal

theorem no_real_reproduction (S : Sampling Ω) (sample : Ω → Vec (n+2)) :
    ¬ RealReproduction S sample := by
  intro h
  exact NativeCubicObstruction.no_cubic S (fun x => A (sample x))
    (fun x => B (sample x)) (fun x => C (sample x))
    (fun x => A_nonneg (h.1 x)) (fun x => B_nonneg (h.1 x)) (cubic_tests h)

theorem no_full_reproduction (S : Sampling Ω) (sample : Ω → Vec (n+2)) :
    ¬ FullReproduction S sample :=
  fun h => no_real_reproduction S sample h.toReal

end Concise.NativeQuaternion
