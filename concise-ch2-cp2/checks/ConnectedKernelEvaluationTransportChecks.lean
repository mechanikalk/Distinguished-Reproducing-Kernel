import Drk.Papers.NoFreeParameters.ConnectedKernelEvaluationTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.ConnectedKernelEvaluationTransport
open Drk.FPL.KernelEvaluationCommutant

section
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

-- Identity transports satisfy the entire global-family requirement, in
-- arbitrary dimension, without an invariant finite reference slice.
example (o : X) (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (hnonreal : ∃ x y, (RKHS.kernel H x y 1).im ≠ 0) :
    ∀ _t : ℝ, ∀ c : ℂ, ∀ f : H,
      (LinearEquiv.refl ℝ H) (c • f) = c • (LinearEquiv.refl ℝ H) f := by
  exact complex_linear o hzero hnonreal
    (fun _ : ℝ => LinearEquiv.refl ℝ H) (fun _ => continuous_const)
    (fun _ => id) (fun _ => Function.surjective_id) (fun _ _ => 1)
    (fun _ _ => one_ne_zero) (by intro t x f; simp) 0 rfl

-- An endpoint conjugating every scalar is incompatible with the calculated
-- identity component on the WHOLE RKHS. The normalized origin supplies a
-- nonzero test vector, with no extra rank/nondegeneracy hypothesis.
example (o : X) (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (hnonreal : ∃ x y, (RKHS.kernel H x y 1).im ≠ 0)
    (U : ℝ → H ≃ₗ[ℝ] H) (hc : ∀ v, Continuous (fun t => U t v))
    (e : ℝ → X → X) (he : ∀ t, Function.Surjective (e t))
    (a : ℝ → X → ℝ) (ha : ∀ t x, a t x ≠ 0)
    (henergy : ∀ t x f, U t (energy x f) = a t x • energy (e t x) (U t f))
    (hidentity : U 0 = LinearEquiv.refl ℝ H)
    (hanti : ∀ c : ℂ, ∀ f, U 1 (c • f) = star c • U 1 f) : False := by
  have hl := complex_linear o hzero hnonreal U hc e he a ha henergy 0 hidentity
  let k := RKHS.kerFun H o 1
  have h := hl 1 Complex.I ((U 1).symm k)
  rw [hanti, LinearEquiv.apply_symm_apply] at h
  have ho := congrArg (fun f : H => f o) h
  simp only [RKHS.coe_smul, Pi.smul_apply, k, RKHS.kerFun_apply, hzero,
    smul_eq_mul, mul_one] at ho
  have him := congrArg Complex.im ho
  norm_num at him
end

#print axioms complex_linear
