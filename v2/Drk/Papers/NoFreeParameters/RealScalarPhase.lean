import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
A real scalar phase preserving a nonzero section's norm has zero first
variation. This is calculated from delta(t)^2=1 by differentiating the square;
no global connectedness or choice of complex structure is needed.

This tests the real scalar analogue of the section-fiber phase orbit. It does
not assert that every real kernel transport is scalar on a section line, or
exclude real geometric candidates: nontrivial real operator rotations can
move sections outside one fixed real line. Such an identification is not a
consequence added to ClosureProposal or Analytic.Realizes here.
-/

noncomputable section
namespace Drk.FPL.RealScalarPhase

open Filter Topology

/-- A differentiable real unit scalar cannot have nonzero infinitesimal phase.
Only the unit equation near the evaluated event is required. -/
-- Review role: MAIN | RealScalarPhase.unit_phase_derivative_zero
theorem unit_phase_derivative_zero {delta : ℝ → ℝ} {d t₀ : ℝ}
    (hd : HasDerivAt delta d t₀)
    (hunit : ∀ᶠ t in 𝓝 t₀, delta t ^ 2 = 1) : d = 0 := by
  have hc : HasDerivAt (fun t => delta t ^ 2) 0 t₀ :=
    (hasDerivAt_const t₀ (1 : ℝ)).congr_of_eventuallyEq hunit
  have hp : 2 * delta t₀ * d = 0 := by
    simpa using (hd.fun_pow 2).unique hc
  have hn : delta t₀ ≠ 0 := by
    intro hz
    have hu := hunit.self_of_nhds
    simp [hz] at hu
  exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) hn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit equation is forced by preserving one nonzero section's norm;
it need not be independently supplied as phase normalization. -/
-- Review role: BRIDGE | RealScalarPhase.square_eq_one_of_section_norm
theorem square_eq_one_of_section_norm {k : E} (hk : k ≠ 0) {a : ℝ}
    (hmetric : ‖a • k‖ = ‖k‖) : a ^ 2 = 1 := by
  rw [norm_smul, Real.norm_eq_abs] at hmetric
  have ha : |a| = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hk)
    (by simpa only [one_mul] using hmetric)
  nlinarith [sq_abs a]

/-- Apply the unit-scalar calculation to the same norm-preserving section
orbit, without assuming any complex scalar action. -/
-- Review role: MAIN | RealScalarPhase.scalar_derivative_zero_of_section_norm
theorem scalar_derivative_zero_of_section_norm {k : E} (hk : k ≠ 0)
    {delta : ℝ → ℝ} {d t₀ : ℝ} (hd : HasDerivAt delta d t₀)
    (hmetric : ∀ᶠ t in 𝓝 t₀, ‖delta t • k‖ = ‖k‖) : d = 0 := by
  apply unit_phase_derivative_zero hd
  filter_upwards [hmetric] with t ht
  exact square_eq_one_of_section_norm hk ht

/-- The actual real scalar section curve itself has derivative zero. A
nonzero real section alone therefore supplies no nonzero scalar phase orbit. -/
-- Review role: MAIN | RealScalarPhase.section_curve_hasDerivAt_zero
theorem section_curve_hasDerivAt_zero {k : E} (hk : k ≠ 0)
    {delta : ℝ → ℝ} {d t₀ : ℝ} (hd : HasDerivAt delta d t₀)
    (hmetric : ∀ᶠ t in 𝓝 t₀, ‖delta t • k‖ = ‖k‖) :
    HasDerivAt (fun t => delta t • k) 0 t₀ := by
  have hz := scalar_derivative_zero_of_section_norm hk hd hmetric
  simpa only [hz, zero_smul] using hd.smul_const k

/-- A proposed nonzero response is incompatible with THIS real scalar
norm-preserving orbit. Identification with that orbit remains explicit. -/
-- Review role: MAIN | RealScalarPhase.no_nonzero_scalar_section_response
theorem no_nonzero_scalar_section_response {k : E} (hk : k ≠ 0)
    {delta : ℝ → ℝ} {d t₀ : ℝ} (hd : HasDerivAt delta d t₀)
    (hmetric : ∀ᶠ t in 𝓝 t₀, ‖delta t • k‖ = ‖k‖)
    {v : E} (hv : HasDerivAt (fun t => delta t • k) v t₀) (hne : v ≠ 0) : False :=
  hne (hv.unique (section_curve_hasDerivAt_zero hk hd hmetric))

end Drk.FPL.RealScalarPhase
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
