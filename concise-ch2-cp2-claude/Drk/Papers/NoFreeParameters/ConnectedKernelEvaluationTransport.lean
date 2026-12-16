import Drk.Papers.NoFreeParameters.KernelEvaluationCommutant
import Drk.Papers.NoFreeParameters.ConnectedScalarTransport

/-!
Connected transport of the COMPLETE scalar RKHS evaluation family fixes its
complex orientation. This uses no invariant finite-dimensional slice. The
tested transports begin as real-linear equivalences, and their complex law
is derived from the actual evaluation-adjoint commutant and continuity.

The kernel's scalar RKHS realization, origin normalization, nonreal value,
and covariance of the same local evaluation family are explicit inputs.
They are not supplied by abstract presentation-limit existence alone.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ConnectedKernelEvaluationTransport

open KernelEvaluationCommutant

variable {H X T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    [TopologicalSpace T] [PreconnectedSpace T]

/-- The same local-adjoint covariance fixes scalar orientation globally,
without asserting that any finite reference slice is preserved. -/
-- Review role: MAIN | ConnectedKernelEvaluationTransport.complex_linear
theorem complex_linear (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (hnonreal : ∃ x y, (RKHS.kernel H x y 1).im ≠ 0)
    (U : T → H ≃ₗ[ℝ] H) (hcontinuous : ∀ v, Continuous (fun t => U t v))
    (e : T → X → X) (he : ∀ t, Function.Surjective (e t))
    (a : T → X → ℝ) (ha : ∀ t x, a t x ≠ 0)
    (henergy : ∀ t x f, U t (energy x f) = a t x • energy (e t x) (U t f))
    (t₀ : T) (hidentity : U t₀ = LinearEquiv.refl ℝ H) :
    ∀ t, ∀ c : ℂ, ∀ f, U t (c • f) = c • U t f := by
  have hk : RKHS.kerFun H o 1 ≠ 0 := by
    intro hz
    have h := congrArg (fun f : H => f o) hz
    dsimp only at h
    rw [RKHS.kerFun_apply, hzero, RKHS.coe_zero, Pi.zero_apply] at h
    exact one_ne_zero h
  letI : Nontrivial H := ⟨⟨RKHS.kerFun H o 1, 0, hk⟩⟩
  apply ConnectedScalarTransport.linear_of_connected U hcontinuous
    (fun t => normalizer_complex_or_conjugate o hzero hnonreal
      (U t) (e t) (he t) (a t) (ha t) (henergy t)) t₀
  intro c f
  simp only [hidentity, LinearEquiv.refl_apply]

end Drk.FPL.ConnectedKernelEvaluationTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
