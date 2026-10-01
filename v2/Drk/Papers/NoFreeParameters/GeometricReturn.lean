-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.ConjunctiveReturn
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.UniformSpace.Cauchy

/-!
Geometric consequences of the EXISTING exact-return and scalar-conclusion theorems.

No DRK predicate is strengthened. The main `of_scalar_conclusions` theorems consume
the already established `ConjunctiveReturn.ScalarConclusions` on the same RKHS.
They prove a global inverse and a surjective isometry for the two-term return,
and use the existing completeness of that RKHS to rule out a missing endpoint
for a Cauchy continuation. A same-speed rotation is derived, not imposed.

This module does not identify RKHS completeness with geodesic completeness of
the evaluation manifold. It does not assert a CH2 covering from a local chart:
that Riemannian local-isometry extension theorem and its geometric realization
are not supplied by the current DRK interface.
-/

noncomputable section
namespace Drk.FPL.GeometricReturn

open Filter Topology
open Drk.DRK
open scoped InnerProductSpace

section Metric

variable {M : Type*} [MetricSpace M] [CompleteSpace M]

/-- Metric completeness is exactly what supplies the endpoint of a Cauchy
continuation. Uniqueness follows from the metric topology. -/
-- Review role: SUPPORT | GeometricReturn.unique_endpoint_of_cauchy
theorem unique_endpoint_of_cauchy (γ : ℕ → M) (hγ : CauchySeq γ) :
    ∃! x : M, Tendsto γ atTop (𝓝 x) := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hγ
  exact ⟨x, hx, fun _ hy => tendsto_nhds_unique hy hx⟩

omit [CompleteSpace M] in
/-- A finite remaining-length bound makes a continuation Cauchy. This lemma
uses an explicit geometric distance estimate, not analytic continuation. -/
-- Review role: SUPPORT | GeometricReturn.cauchy_of_remaining_length
theorem cauchy_of_remaining_length (γ : ℕ → M) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0))
    (hcontrol : ∀ m n, dist (γ m) (γ n) ≤ |r m| + |r n|) :
    CauchySeq γ := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have he : ∀ᶠ n in atTop, |r n| < ε / 2 := by
    have h := (Metric.tendsto_atTop.1 hr) (ε / 2) (by positivity)
    exact Filter.eventually_atTop.2 (by simpa only [Real.dist_eq, sub_zero] using h)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 he
  refine ⟨N, fun m hm n hn => ?_⟩
  exact lt_of_le_of_lt (hcontrol m n) (by linarith [hN m hm, hN n hn])

-- Review role: SUPPORT | GeometricReturn.unique_endpoint_of_remaining_length
theorem unique_endpoint_of_remaining_length (γ : ℕ → M) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0))
    (hcontrol : ∀ m n, dist (γ m) (γ n) ≤ |r m| + |r n|) :
    ∃! x : M, Tendsto γ atTop (𝓝 x) :=
  unique_endpoint_of_cauchy γ (cauchy_of_remaining_length γ r hr hcontrol)

end Metric

section ExactKernel

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- Reuse exact kernel return to derive the metric isometry. -/
-- Review role: SUPPORT | GeometricReturn.isometry_of_kernel_return
theorem isometry_of_kernel_return (T : H →L[ℂ] H)
    (hT : KernelTransport.ReturnsKernel T) : Isometry T :=
  (T.toLinearMap.isometryOfInner (KernelTransport.inner_preserved T hT)).isometry

/-- A returned complete RKHS has closed image: no finite-distance limit of
returned points lies outside that image. -/
-- Review role: SUPPORT | GeometricReturn.closed_range_of_kernel_return
theorem closed_range_of_kernel_return (T : H →L[ℂ] H)
    (hT : KernelTransport.ReturnsKernel T) : IsClosed (Set.range T) :=
  (isometry_of_kernel_return T hT).isClosedEmbedding.isClosed_range

/-- Exact return preserves a continuation and its endpoint, on the SAME H. -/
-- Review role: SUPPORT | GeometricReturn.endpoint_of_kernel_return
theorem endpoint_of_kernel_return (T : H →L[ℂ] H)
    (hT : KernelTransport.ReturnsKernel T) (γ : ℕ → H) (hγ : CauchySeq γ) :
    ∃ x : H, Tendsto γ atTop (𝓝 x) ∧
      Tendsto (fun n => T (γ n)) atTop (𝓝 (T x)) := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hγ
  exact ⟨x, hx, (isometry_of_kernel_return T hT).continuous.continuousAt.tendsto.comp hx⟩

omit [CompleteSpace H] in
/-- The reverse member of a two-term family has the same product in either
order. This is a polynomial calculation, with no dimension assumption. -/
-- Review role: SUPPORT | GeometricReturn.reverse_products
theorem reverse_products (Q : H →L[ℂ] H) (a b : ℝ) :
    ReturnInvariant.twoTerm Q a b * ReturnInvariant.twoTerm Q a (-b) =
      ReturnInvariant.twoTerm Q a (-b) * ReturnInvariant.twoTerm Q a b := by
  simp only [ReturnInvariant.twoTerm, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one]
  push_cast
  module

-- Review role: SUPPORT | GeometricReturn.adjoint_twoTerm
theorem adjoint_twoTerm (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q) (a b : ℝ) :
    (ReturnInvariant.twoTerm Q a b).adjoint = ReturnInvariant.twoTerm Q a (-b) := by
  change star (ReturnInvariant.twoTerm Q a b) = _
  have hstar : star Q = -Q := hQ
  simp [ReturnInvariant.twoTerm, star_add, star_smul, hstar]

/-- Exact return and the existing skew relation give an actual two-sided
inverse. No surjectivity, covering, or finite-dimensionality premise is added. -/
-- Review role: SUPPORT | GeometricReturn.two_sided_inverse_of_return
theorem two_sided_inverse_of_return (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    (a b : ℝ) (hT : KernelTransport.ReturnsKernel (ReturnInvariant.twoTerm Q a b)) :
    ReturnInvariant.twoTerm Q a (-b) * ReturnInvariant.twoTerm Q a b = 1 ∧
      ReturnInvariant.twoTerm Q a b * ReturnInvariant.twoTerm Q a (-b) = 1 := by
  have hg := (ReturnInvariant.returns_iff_gram _).1 hT
  rw [adjoint_twoTerm Q hQ a b] at hg
  exact ⟨hg, (reverse_products Q a b).trans hg⟩

-- Review role: SUPPORT | GeometricReturn.surjective_of_return
theorem surjective_of_return (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    (a b : ℝ) (hT : KernelTransport.ReturnsKernel (ReturnInvariant.twoTerm Q a b)) :
    Function.Surjective (ReturnInvariant.twoTerm Q a b) := by
  intro y
  refine ⟨ReturnInvariant.twoTerm Q a (-b) y, ?_⟩
  change (ReturnInvariant.twoTerm Q a b * ReturnInvariant.twoTerm Q a (-b)) y = y
  rw [(two_sided_inverse_of_return Q hQ a b hT).2]
  rfl

/-- Global metric equivalence, constructed with its explicit reverse return. -/
-- Review role: BRIDGE | GeometricReturn.returnIsometryEquiv
def returnIsometryEquiv (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    (a b : ℝ) (hT : KernelTransport.ReturnsKernel (ReturnInvariant.twoTerm Q a b)) : H ≃ᵢ H where
  toFun := ReturnInvariant.twoTerm Q a b
  invFun := ReturnInvariant.twoTerm Q a (-b)
  left_inv y := by
    change (ReturnInvariant.twoTerm Q a (-b) * ReturnInvariant.twoTerm Q a b) y = y
    rw [(two_sided_inverse_of_return Q hQ a b hT).1]
    rfl
  right_inv y := by
    change (ReturnInvariant.twoTerm Q a b * ReturnInvariant.twoTerm Q a (-b)) y = y
    rw [(two_sided_inverse_of_return Q hQ a b hT).2]
    rfl
  isometry_toFun := isometry_of_kernel_return _ hT

/-- All hypotheses are the already established joint scalar conclusions. -/
-- Review role: SUPPORT | GeometricReturn.returns_of_scalar_conclusions
theorem returns_of_scalar_conclusions {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) :
    KernelTransport.ReturnsKernel (ReturnInvariant.twoTerm Q a b) := by
  apply (ReturnInvariant.returns_iff_defect_zero _).2
  exact ConjunctiveReturn.no_kernel_defect_of_scalar_conclusions h

-- Review role: BRIDGE | GeometricReturn.isometryEquiv_of_scalar_conclusions
def isometryEquiv_of_scalar_conclusions (X : Type*) [RKHS ℂ H X ℂ]
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) : H ≃ᵢ H :=
  returnIsometryEquiv Q h.1 a b (returns_of_scalar_conclusions (X := X) h)

include X in
-- Review role: SUPPORT | GeometricReturn.surjective_of_scalar_conclusions
theorem surjective_of_scalar_conclusions {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) :
    Function.Surjective (ReturnInvariant.twoTerm Q a b) :=
  surjective_of_return Q h.1 a b (returns_of_scalar_conclusions (X := X) h)

include X in
-- Review role: SUPPORT | GeometricReturn.endpoint_of_scalar_conclusions
theorem endpoint_of_scalar_conclusions {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (γ : ℕ → H) (hγ : CauchySeq γ) :
    ∃ x : H, Tendsto γ atTop (𝓝 x) ∧
      Tendsto (fun n => ReturnInvariant.twoTerm Q a b (γ n)) atTop
        (𝓝 (ReturnInvariant.twoTerm Q a b x)) :=
  endpoint_of_kernel_return _ (returns_of_scalar_conclusions (X := X) h) γ hγ

omit [CompleteSpace H] in
/-- A common quadratic return permits only the two signed rates at one
angular speed. No eigenbasis or finite-dimensionality premise is needed. -/
-- Review role: SUPPORT | GeometricReturn.eigenrate_square_of_quadratic
theorem eigenrate_square_of_quadratic (Q : H →L[ℂ] H) {ω r : ℝ}
    (hquad : Q * Q = (-(ω ^ 2 : ℝ) : ℂ) • 1)
    {v : H} (hv : v ≠ 0) (heigen : Q v = ((r : ℂ) * Complex.I) • v) :
    r ^ 2 = ω ^ 2 := by
  have h := congrArg (fun T : H →L[ℂ] H => T v) hquad
  change Q (Q v) = (-(ω ^ 2 : ℝ) : ℂ) • v at h
  rw [heigen, map_smul, heigen, smul_smul] at h
  have hc := (smul_left_injective ℂ hv) h
  have hi : ((r : ℂ) * Complex.I) * ((r : ℂ) * Complex.I) =
      (-(r ^ 2 : ℝ) : ℂ) := by
    calc
      _ = (r : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = _ := by simp
  rw [hi] at hc
  exact neg_injective (by exact_mod_cast hc)

/-- The already derived scalar conclusions fix speed, while retaining both
possible orientations relative to the original complex structure. -/
-- Review role: SUPPORT | GeometricReturn.signed_rates_of_scalar_conclusions
theorem signed_rates_of_scalar_conclusions {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ (v : H) (r : ℝ), v ≠ 0 →
      Q v = ((r : ℂ) * Complex.I) • v → r = ω ∨ r = -ω := by
  obtain ⟨_, _, ω, hω, hquad, _⟩ := h
  exact ⟨ω, hω, fun _ _ hv he =>
    sq_eq_sq_iff_eq_or_eq_neg.mp (eigenrate_square_of_quadratic Q hquad hv he)⟩

include X in
/-- Feed the scalar conclusions of the existing recursive theorem into
global returns at every stage, without a new continuation assumption. -/
-- Review role: BRIDGE | GeometricReturn.recursive_surjective_of_scalar_conclusions
theorem recursive_surjective_of_scalar_conclusions
    (Q : ℕ → H →L[ℂ] H) (u : ℕ → H) (a b : ℕ → ℝ)
    (h : ∀ n, ConjunctiveReturn.ScalarConclusions (Q n) (u n) (a n) (b n)) :
    ∀ n, Function.Surjective (ReturnInvariant.twoTerm (Q n) (a n) (b n)) :=
  fun n => surjective_of_scalar_conclusions (X := X) (h n)

end ExactKernel
end Drk.FPL.GeometricReturn
