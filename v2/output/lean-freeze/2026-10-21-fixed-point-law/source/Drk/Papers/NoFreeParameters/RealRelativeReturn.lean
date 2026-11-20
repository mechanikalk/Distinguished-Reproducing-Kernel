import Drk.Papers.NoFreeParameters.ActualRelativePhaseGenerator
import Mathlib.Analysis.Matrix.Normed

/-!
The real restriction of the SAME carried, state-dependent return.
For a real unit direction and real carried determinant phase, direct evaluation
gives stateGenerator = phase * J. Its direction dependence cancels exactly.
The finite return remains a nonzero quarter turn when the phase is a real unit.

Along any family of admitted states whose direction and phase remain real,
continuity of the phase alone makes this matrix locally constant. The relative
matrix read from the two actual successors is consequently locally the identity,
with zero derivative. Neither direction nor indexed content is assumed constant.

This is a restriction calculation in the implemented CH2/CP2 constructor, not a
new real constructor or an exclusion theorem. It distinguishes its finite return
from a nonzero relative phase generator: the existing complex phase variation
leaves the real restriction and is not used here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.RealRelativeReturn

open Matrix Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open CarriedAnchorFrame CommutatorSelection
open scoped Matrix.Norms.Elementwise

/-- The original real quarter-turn block, in the existing complex matrix carrier. -/
-- Review role: SUPPORT | RealRelativeReturn.quarter
def quarter : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- The defining carried-pair formula loses all direction dependence on its
real unit slice. No unit assumption on the real phase is needed for this identity. -/
-- Review role: MAIN | RealRelativeReturn.sharedReturn_real_formula
theorem sharedReturn_real_formula (δ : ℝ) (u : Fin 2 → ℝ)
    (hu : ∑ j, (u j) ^ 2 = 1) :
    sharedReturn (δ : ℂ) (fun j => (u j : ℂ)) = (δ : ℂ) • quarter := by
  have hunit : (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by simpa only [Fin.sum_univ_two] using hu)
  rw [sharedReturn, tangentGenerator_eq_pairBlock]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [pairBlock, companion, quarter]
    ring
  · simp [pairBlock, companion, quarter]
    linear_combination (δ : ℂ) * hunit
  · simp [pairBlock, companion, quarter]
    linear_combination -(δ : ℂ) * hunit
  · simp [pairBlock, companion, quarter]
    ring

variable {compact : Bool} {Index : Type*}

private theorem real_eq_coe {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) := by
  apply Complex.ext <;> simp [hz]

/-- Evaluate the existing state's generator without replacing its carried fields. -/
-- Review role: MAIN | RealRelativeReturn.stateGenerator_real_formula
theorem stateGenerator_real_formula {s : State compact Index}
    (hs : ValidFrame s) (hphase : s.phase.im = 0)
    (hdirection : ∀ j, (s.direction j).im = 0) :
    stateGenerator s = (s.phase.re : ℂ) • quarter := by
  have hdir : s.direction = fun j => ((s.direction j).re : ℂ) :=
    funext (fun j => real_eq_coe (hdirection j))
  have hu : ∑ j, ((s.direction j).re) ^ 2 = 1 := by
    have hn := hs.2
    conv at hn => lhs; arg 2; ext j; rw [real_eq_coe (hdirection j)]
    simpa only [Complex.normSq_ofReal, pow_two] using hn
  change sharedReturn s.phase s.direction = _
  rw [real_eq_coe hphase, hdir]
  exact sharedReturn_real_formula _ _ hu

/-- Continuity of a real unit phase makes its sign locally constant. -/
-- Review role: BRIDGE | RealRelativeReturn.real_unit_eventually_constant
theorem real_unit_eventually_constant {δ : ℝ → ℝ} {t₀ : ℝ}
    (hcontinuous : ContinuousAt δ t₀)
    (hunit : ∀ᶠ t in 𝓝 t₀, δ t ^ 2 = 1) :
    ∀ᶠ t in 𝓝 t₀, δ t = δ t₀ := by
  have hbase := hunit.self_of_nhds
  have habs : |δ t₀| = 1 := by
    nlinarith [sq_abs (δ t₀), abs_nonneg (δ t₀)]
  have hclose : ∀ᶠ t in 𝓝 t₀, dist (δ t) (δ t₀) < 1 :=
    (Metric.tendsto_nhds.mp hcontinuous) 1 (by norm_num)
  filter_upwards [hunit, hclose] with t ht hnear
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans hbase.symm) with h | h
  · exact h
  · exfalso
    rw [Real.dist_eq, h, show -δ t₀ - δ t₀ = -(2 * δ t₀) by ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), habs] at hnear
    norm_num at hnear

/-- For arbitrary indexed content and moving real direction, the SAME actual
generator is locally constant as soon as the carried real unit phase is continuous. -/
-- Review role: MAIN | RealRelativeReturn.generator_eventually_constant
theorem generator_eventually_constant (s : ℝ → State compact Index) (t₀ : ℝ)
    (hadmitted : ∀ᶠ t in 𝓝 t₀, GluedAdmitted compact Index (s t))
    (hreal : ∀ᶠ t in 𝓝 t₀,
      (s t).phase.im = 0 ∧ ∀ j, ((s t).direction j).im = 0)
    (hcontinuous : ContinuousAt (fun t => (s t).phase.re) t₀) :
    ∀ᶠ t in 𝓝 t₀, stateGenerator (s t) = stateGenerator (s t₀) := by
  have hunit : ∀ᶠ t in 𝓝 t₀, ((s t).phase.re) ^ 2 = 1 := by
    filter_upwards [hadmitted, hreal] with t ht hr
    have hn : |(s t).phase.re| = 1 := by
      have h := ht.2.1
      rw [real_eq_coe hr.1, Complex.norm_real, Real.norm_eq_abs] at h
      exact h
    nlinarith [sq_abs ((s t).phase.re)]
  have hphase := real_unit_eventually_constant hcontinuous hunit
  have hs₀ := hadmitted.self_of_nhds
  have hr₀ := hreal.self_of_nhds
  filter_upwards [hadmitted, hreal, hphase] with t ht hr he
  rw [stateGenerator_real_formula ht.2 hr.1 hr.2,
    stateGenerator_real_formula hs₀.2 hr₀.1 hr₀.2, he]

/-- Compare the matrices regenerated by the literal two produced states. -/
-- Review role: SUPPORT | RealRelativeReturn.comparison
def comparison (s : ℝ → State compact Index) (t₀ t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  stateGenerator ((gluedProposal compact Index).successor (s t)) *
    (stateGenerator ((gluedProposal compact Index).successor (s t₀))).conjTranspose

/-- The actual successor readout is locally the identity. Both factors use
regeneration of this same constructor, not a separately supplied flow. -/
-- Review role: MAIN | RealRelativeReturn.comparison_eventually_one
theorem comparison_eventually_one (s : ℝ → State compact Index) (t₀ : ℝ)
    (hadmitted : ∀ᶠ t in 𝓝 t₀, GluedAdmitted compact Index (s t))
    (hreal : ∀ᶠ t in 𝓝 t₀,
      (s t).phase.im = 0 ∧ ∀ j, ((s t).direction j).im = 0)
    (hcontinuous : ContinuousAt (fun t => (s t).phase.re) t₀) :
    ∀ᶠ t in 𝓝 t₀, comparison s t₀ t = 1 := by
  have hs₀ := hadmitted.self_of_nhds
  have hconstant := generator_eventually_constant s t₀ hadmitted hreal hcontinuous
  filter_upwards [hadmitted, hconstant] with t ht he
  unfold comparison
  rw [glued_actual_successor, glued_generator compact Index ht,
    glued_actual_successor, glued_generator compact Index hs₀, he]
  exact mul_eq_one_comm.mp
    (sharedReturn_unitary (s t₀).phase (s t₀).direction hs₀.2.1 hs₀.2.2)

/-- The phase-relative matrix response vanishes for every such real state family;
the nonzero finite quarter return is not being set to zero. -/
-- Review role: MAIN | RealRelativeReturn.comparison_hasDerivAt_zero
theorem comparison_hasDerivAt_zero (s : ℝ → State compact Index) (t₀ : ℝ)
    (hadmitted : ∀ᶠ t in 𝓝 t₀, GluedAdmitted compact Index (s t))
    (hreal : ∀ᶠ t in 𝓝 t₀,
      (s t).phase.im = 0 ∧ ∀ j, ((s t).direction j).im = 0)
    (hcontinuous : ContinuousAt (fun t => (s t).phase.re) t₀) :
    HasDerivAt (comparison s t₀) 0 t₀ :=
  (hasDerivAt_const t₀ (1 : Matrix (Fin 2) (Fin 2) ℂ)).congr_of_eventuallyEq
    (comparison_eventually_one s t₀ hadmitted hreal hcontinuous)

end Drk.FPL.RealRelativeReturn
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
