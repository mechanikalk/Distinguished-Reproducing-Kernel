-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.QuadraticEuler
import Drk.Papers.DistinguishedReproducingKernel.ReturnBalance
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
Joint metric/return consequences for one real response action.

The positive return period and complete cyclic exhaustion are CONCLUSIONS
below, replacing two premises of the earlier quadratic-return theorem.
Quadratic generation, identification of the metric-preserving scalar flow,
and containment of actual state increments in its generated channel remain
explicit construction obligations. They are not declared consequences of C3.
No complex structure on the horizontal response is supplied.
-/

noncomputable section
namespace Drk.FPL.MetricReturn

open Filter Topology
open QuadraticReturn

section Infinitesimal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A locally constant response norm has a tangent perpendicular to its state. -/
-- Review role: ALTERNATIVE | MetricReturn.inner_zero_of_preserved_norm
theorem inner_zero_of_preserved_norm {f : ℝ → E} {v w : E}
    (hzero : f 0 = v) (hf : HasDerivAt f w 0)
    (hmetric : ∀ᶠ t in 𝓝 (0 : ℝ), ‖f t‖ = ‖v‖) : inner ℝ v w = 0 := by
  have hinner := hf.inner ℝ hf
  have hc : HasDerivAt (fun t => inner ℝ (f t) (f t)) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (‖v‖ ^ 2)).congr_of_eventuallyEq
    filter_upwards [hmetric] with t ht
    rw [real_inner_self_eq_norm_sq, ht]
  have heq := hinner.unique hc
  rw [hzero, ← real_inner_comm w v] at heq
  linarith

end Infinitesimal

section Action

variable {A E : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Module A E] [IsScalarTower ℝ A E]

/-- Real-linear orbit map for the existing scalar action; no cyclicity is assumed. -/
-- Review role: ALTERNATIVE | MetricReturn.orbitMap
def orbitMap (u : E) : A →ₗ[ℝ] E :=
  (LinearMap.toSpanSingleton A E u).restrictScalars ℝ

/-- The generated channel before any assertion that it exhausts the response. -/
-- Review role: ALTERNATIVE | MetricReturn.channel
def channel (u : E) : Submodule ℝ E := (orbitMap (A := A) u).range

-- Review role: ALTERNATIVE | MetricReturn.channel_finiteDimensional
instance channel_finiteDimensional (u : E) : FiniteDimensional ℝ (channel (A := A) u) :=
  LinearMap.finiteDimensional_range _

/-- Differentiation uses the actual algebra exponential and the given action. -/
-- Review role: ALTERNATIVE | MetricReturn.scalar_flow_derivative
theorem scalar_flow_derivative [CompleteSpace A] (Q : A) (v : E) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Q) • v) (Q • v) 0 := by
  let f := (orbitMap (A := A) v).toContinuousLinearMap
  have h := f.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_smul_const Q (0 : ℝ))
  simpa [f, orbitMap] using h

/-- The maintained real metric supplies the infinitesimal condition; it is
not imposed as a complex/skew generator axiom. -/
-- Review role: ALTERNATIVE | MetricReturn.generator_inner_zero
theorem generator_inner_zero [CompleteSpace A] (Q : A)
    (hmetric : ∀ v : E, ∀ᶠ t : ℝ in 𝓝 0,
      ‖NormedSpace.exp (t • Q) • v‖ = ‖v‖) (v : E) :
    inner ℝ v (Q • v) = 0 :=
  inner_zero_of_preserved_norm (by simp) (scalar_flow_derivative Q v) (hmetric v)

omit [FiniteDimensional ℝ A] in
/-- Nonzero response plus preservation of the real metric fixes BOTH
quadratic coefficients. No period, complex structure, or cyclicity is used. -/
-- Review role: ALTERNATIVE | MetricReturn.coefficients_of_metric_response
theorem coefficients_of_metric_response (Q : A) {a b : ℝ}
    (hquad : Q * Q = a • 1 + b • Q)
    (horth : ∀ v : E, inner ℝ v (Q • v) = 0)
    (u : E) (hresponse : Q • u ≠ 0) : b = 0 ∧ a < 0 := by
  have hu : u ≠ 0 := by intro h; exact hresponse (by simp [h])
  have hqu : Q • (Q • u) = a • u + b • (Q • u) := by
    rw [← mul_smul, hquad, add_smul, smul_assoc, smul_assoc, one_smul]
  have hcross := horth (u + Q • u)
  simp only [smul_add, inner_add_left, inner_add_right, horth, zero_add, add_zero]
    at hcross
  have hfirst := horth (Q • u)
  rw [hqu, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    ← real_inner_comm (Q • u) u, horth, mul_zero, zero_add] at hfirst
  have hpos : 0 < inner ℝ (Q • u) (Q • u) := real_inner_self_pos.mpr hresponse
  have hb : b = 0 := (mul_eq_zero.mp hfirst).resolve_right (ne_of_gt hpos)
  rw [hqu, hb, zero_smul, add_zero, real_inner_smul_right] at hcross
  have hupos : 0 < inner ℝ u u := real_inner_self_pos.mpr hu
  exact ⟨hb, by nlinarith⟩

/-- Classification now follows from the conjunction of quadratic generation,
nonzero response and the maintained metric. Positive periodicity is no longer
an input. The identification of this scalar flow with DRK remains explicit. -/
-- Review role: ALTERNATIVE | MetricReturn.complex_classification_of_metric
theorem complex_classification_of_metric [Nontrivial A] [CompleteSpace A]
    (Q : A) (hdim : Module.finrank ℝ A = 2)
    (hgen : Algebra.adjoin ℝ {Q} = ⊤)
    (hmetric : ∀ v : E, ∀ᶠ t : ℝ in 𝓝 0,
      ‖NormedSpace.exp (t • Q) • v‖ = ‖v‖)
    (u : E) (hresponse : Q • u ≠ 0) :
    ∃ w : ℝ, 0 < w ∧ ∃ e : A ≃ₐ[ℝ] ℂ, e Q = (w : ℂ) * Complex.I := by
  obtain ⟨a, b, hquad⟩ := exists_quadratic_relation Q hdim hgen
  obtain ⟨hb, ha⟩ := coefficients_of_metric_response Q hquad
    (generator_inner_zero Q hmetric) u hresponse
  subst b
  exact complex_classification_of_negative_relation Q hdim hgen hquad ha

/-- Complete horizontal exhaustion from actual whole-state increments. The
horizontal chart E embeds isometrically in the separate whole-state chart F;
no complex scalar action is imposed on the real phase or on all of F. -/
-- Review role: ALTERNATIVE | MetricReturn.cyclicity_of_actual_action
theorem cyclicity_of_actual_action {Kernel F : Type*} [Zero Kernel]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : DRK.ClosureProposal Kernel F) {s : F}
    (hdiff : DifferentiableAt ℝ (P.successor) s)
    (hmetric : ∀ᶠ x in 𝓝 s,
      ‖P.successor x -
        P.successor s‖ = ‖x - s‖)
    (ι : E →ₗᵢ[ℝ] F) (u : E)
    (hincrements : ∀ v : E, ∀ᶠ t : ℝ in 𝓝 0,
      P.successor (s + t • ι v) -
        P.successor s ∈
          (channel (A := A) u).map ι.toLinearMap) :
    ∀ v : E, ∃ a : A, a • u = v := by
  let L := (channel (A := A) u).map ι.toLinearMap
  have hLA : L ≤ ι.toLinearMap.range := by
    rintro _ ⟨v, _, rfl⟩
    exact ⟨v, rfl⟩
  have hexhaust := DRK.WholeStateResponse.exhaustion_of_actual_action P hdiff hmetric
    ι.toLinearMap.range L hLA (by
      rintro _ ⟨v, rfl⟩
      exact hincrements v)
  intro v
  have hv : ι v ∈ L := by rw [← hexhaust]; exact ⟨v, rfl⟩
  obtain ⟨w, ⟨a, ha⟩, hw⟩ := hv
  exact ⟨a, ha.trans (ι.injective hw)⟩

end Action

section Joint

variable {A E : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [Nontrivial A] [FiniteDimensional ℝ A] [CompleteSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Module A E] [IsScalarTower ℝ A E]

/-- Results only: cyclic exhaustion, the derived scalar field, quadratic
identity, Euler half-return, full return, minimal period and horizontal rank. -/
-- Review role: ALTERNATIVE | MetricReturn.Conclusions
def Conclusions (Q : A) (u : E) : Prop :=
  (∀ v : E, ∃ a : A, a • u = v) ∧
  ∃ w : ℝ, 0 < w ∧ ∃ e : A ≃ₐ[ℝ] ℂ,
    e Q = (w : ℂ) * Complex.I ∧
    Q ^ 2 = (-(w ^ 2)) • (1 : A) ∧
    normalizedGenerator Q w ^ 2 = -(1 : A) ∧
    NormedSpace.exp ((Real.pi / w) • Q) + 1 = 0 ∧
    NormedSpace.exp (Real.pi • normalizedGenerator Q w) + 1 = 0 ∧
    NormedSpace.exp ((2 * Real.pi / w) • Q) = 1 ∧
    (∀ t : ℝ, 0 < t → NormedSpace.exp (t • Q) = 1 → 2 * Real.pi / w ≤ t) ∧
    (letI := complexModule (E := E) e; Module.finrank ℂ E = 1)

/-- Use the joint restrictions on the same action. Positive periodicity,
cyclic exhaustion and complex dimension one do not occur among the premises.
The quadratic channel and its actual-increment containment still do. -/
-- Review role: ALTERNATIVE | MetricReturn.joint_consequences
theorem joint_consequences {Kernel F : Type*} [Zero Kernel]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : DRK.ClosureProposal Kernel F) {s : F}
    (hdiff : DifferentiableAt ℝ (P.successor) s)
    (hmetric : ∀ᶠ x in 𝓝 s,
      ‖P.successor x -
        P.successor s‖ = ‖x - s‖)
    (ι : E →ₗᵢ[ℝ] F) (Q : A) (u : E)
    (hdim : Module.finrank ℝ A = 2) (hgen : Algebra.adjoin ℝ {Q} = ⊤)
    (hscalar : ∀ v : E, ∀ᶠ t : ℝ in 𝓝 0,
      ‖NormedSpace.exp (t • Q) • v‖ = ‖v‖)
    (hresponse : Q • u ≠ 0)
    (hincrements : ∀ v : E, ∀ᶠ t : ℝ in 𝓝 0,
      P.successor (s + t • ι v) -
        P.successor s ∈
          (channel (A := A) u).map ι.toLinearMap) : Conclusions Q u := by
  have hcyclic := cyclicity_of_actual_action P hdiff hmetric ι u hincrements
  have hu : u ≠ 0 := by intro h; exact hresponse (by simp [h])
  obtain ⟨w, hw, e, he⟩ := complex_classification_of_metric Q hdim hgen hscalar u hresponse
  exact ⟨hcyclic, w, hw, e, he, generator_square Q e he,
    normalized_square Q hw e he, half_return Q hw e he, normalized_half_return Q hw e he,
    full_return Q hw e he, fun _ ht hr => least_positive_return Q hw e he ht hr,
    cyclic_complex_dimension e u hu hcyclic⟩

/-- Add exact reproduction and its verified horizontal/real-phase formula to
the joint argument. Stationarity, cancellation and nonzero horizontal generator
response are derived from the branch and the nonzero phase CONTRIBUTION.
This is conditional on the displayed response realization, not an inhabitant
of the unrestricted full-datum C5–C7 necessity target. -/
-- Review role: ALTERNATIVE | MetricReturn.joint_consequences_of_branch
theorem joint_consequences_of_branch {Kernel F : Type*}
    [NormedAddCommGroup Kernel] [NormedSpace ℝ Kernel]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : DRK.ClosureProposal Kernel F) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) {s : F} (hopen : ∀ᶠ x in 𝓝 s, D.admitted x)
    (hdiff : DifferentiableAt ℝ (P.successor) s)
    (hmetric : ∀ᶠ x in 𝓝 s,
      ‖P.successor x -
        P.successor s‖ = ‖x - s‖)
    (ι : E →ₗᵢ[ℝ] F) (Q : A) (u : E)
    (hdim : Module.finrank ℝ A = 2) (hgen : Algebra.adjoin ℝ {Q} = ⊤)
    (hscalar : ∀ v : E, ∀ᶠ t : ℝ in 𝓝 0,
      ‖NormedSpace.exp (t • Q) • v‖ = ‖v‖)
    (hincrements : ∀ v : E, ∀ᶠ t : ℝ in 𝓝 0,
      P.successor (s + t • ι v) -
        P.successor s ∈
          (channel (A := A) u).map ι.toLinearMap)
    {horizontal : F → E} {phase : F → ℝ} {joint : E × ℝ → Kernel}
    {dH : F →L[ℝ] E} {dV : F →L[ℝ] ℝ} {dJoint : E × ℝ →L[ℝ] Kernel}
    (hformula : ∀ᶠ x in 𝓝 s,
      DRK.ReturnBalance.kernelReturn P x = joint (horizontal x, phase x))
    (hH : HasFDerivAt horizontal dH s) (hV : HasFDerivAt phase dV s)
    (hJoint : HasFDerivAt joint dJoint (horizontal s, phase s))
    (v : F) (hresponse_id : dH v = Q • u) (hphase : dJoint (0, dV v) ≠ 0) :
    HasFDerivAt (DRK.ReturnBalance.kernelReturn P) (0 : F →L[ℝ] Kernel) s ∧
    (∀ z : F, dJoint (dH z, 0) + dJoint (0, dV z) = 0) ∧
    Q • u ≠ 0 ∧ Conclusions Q u := by
  have hzero := DRK.ReturnBalance.return_hasFDerivAt_zero_of_branch P D B hopen
  have hbalance := DRK.ReturnBalance.stationary_balance P hzero hformula hH hV hJoint
  have hnonzero := DRK.ReturnBalance.horizontal_nonzero_of_balance (hbalance v) hphase
  have hresponse : Q • u ≠ 0 := by
    intro h
    apply hnonzero
    rw [hresponse_id, h]
    exact dJoint.map_zero
  exact ⟨hzero, hbalance, hresponse,
    joint_consequences P hdiff hmetric ι Q u hdim hgen hscalar hresponse hincrements⟩

end Joint
end Drk.FPL.MetricReturn
