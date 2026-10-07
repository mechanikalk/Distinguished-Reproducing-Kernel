import Drk.Papers.NoFreeParameters.RecursivePhaseWitness
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
Nonzero derivatives of an actual scalar phase witness give nonzero finite
witnesses arbitrarily close to the base phase. The phase parameter describes
variation of the admitted input; it is not the discrete reproductive event
index or a limit index in an evaluation presentation.

The concrete calculation fixes the first produced event and the spatial probe
while varying only the input determinant phase. No identification of evaluation
limits with time, or persistence of detection throughout a complete return
cycle, is asserted. Generic weighted covariance remains an explicit premise
of the dimension-selection bridge.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.PhaseWitnessVariation

open Filter Topology FinitePhaseObstruction SymmetricCandidateStates RecursivePhaseWitness

/-- A nonzero derivative prevents a scalar observable from vanishing on any
neighborhood. This conclusion does not require its value at zero to vanish. -/
-- Review role: BRIDGE | PhaseWitnessVariation.exists_nonzero_near_of_derivative
theorem exists_nonzero_near_of_derivative (W : ℝ → ℂ) {d : ℂ}
    (hder : HasDerivAt W d 0) (hd : d ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, |t| < ε ∧ W t ≠ 0 := by
  by_contra! h
  have heq : W =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    exact h t (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht)
  have hconst : HasDerivAt (fun _ : ℝ => (0 : ℂ)) d 0 :=
    hder.congr_of_eventuallyEq heq.symm
  exact hd (hconst.unique (hasDerivAt_const 0 (0 : ℂ)))

/-- If the observable vanishes at the base phase, the detecting phases can
also be required to differ from that base phase. -/
-- Review role: BRIDGE | PhaseWitnessVariation.exists_punctured_nonzero_near_of_derivative
theorem exists_punctured_nonzero_near_of_derivative (W : ℝ → ℂ)
    (hzero : W 0 = 0) {d : ℂ} (hder : HasDerivAt W d 0) (hd : d ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < |t| ∧ |t| < ε ∧ W t ≠ 0 := by
  obtain ⟨t, ht, hne⟩ := exists_nonzero_near_of_derivative W hder hd ε hε
  refine ⟨t, abs_pos.mpr ?_, ht, hne⟩
  intro ht0
  exact hne (ht0 ▸ hzero)

/-- A nonzero calculated phase derivative supplies the finite witness needed
by the coordinate obstruction. Unit phases are needed only near the base. -/
-- Review role: ALTERNATIVE | PhaseWitnessVariation.dimension_two_of_phaseWitness_derivative
theorem dimension_two_of_phaseWitness_derivative {n : ℕ}
    (a b : Fin n) (hba : b ≠ a) (f : ℂ → Vec n → ℂ)
    (hcov : WeightedPhaseCovariant a f) (η : ℝ → ℂ) (δ : ℂ)
    (hηzero : η 0 = δ) (hδ : ‖δ‖ = 1)
    (hunit : ∀ᶠ t in 𝓝 0, ‖η t‖ = 1) (r : ℂ) {d : ℂ}
    (hder : HasDerivAt
      (fun t => phaseWitness f (η t) δ (r • coordinateAnchor b)) d 0)
    (hd : d ≠ 0) : n = 2 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hunit
  have hzero : phaseWitness f (η 0) δ (r • coordinateAnchor b) = 0 := by
    rw [hηzero, phaseWitness]
    ring
  obtain ⟨t, _, ht, hne⟩ := exists_punctured_nonzero_near_of_derivative
    (fun t => phaseWitness f (η t) δ (r • coordinateAnchor b)) hzero hder hd ε hε
  have hη : ‖η t‖ = 1 := hball (by simpa only [dist_zero_right, Real.norm_eq_abs] using ht)
  exact dimension_two_of_phaseWitness a b hba f hcov hη hδ r hne

/-- The actual first-event section witness at one fixed interior probe,
with phase exp(it) supplied in the input state. -/
-- Review role: SUPPORT | PhaseWitnessVariation.variedWitness
def variedWitness (compact : Bool) (t : ℝ) : ℂ :=
  phaseWitness (producedAfter compact 1) (Complex.exp ((t : ℂ) * Complex.I))
    1 ![0, (1 / 2 : ℂ)]

-- Review role: BRIDGE | PhaseWitnessVariation.variedWitness_zero
theorem variedWitness_zero (compact : Bool) : variedWitness compact 0 = 0 := by
  simp [variedWitness, phaseWitness]

/-- Differentiate the same actual first produced section at a fixed probe.
The origin factors are evaluated from its formula, rather than normalized. -/
-- Review role: BRIDGE | PhaseWitnessVariation.variedWitness_hasDerivAt
theorem variedWitness_hasDerivAt (compact : Bool) :
    HasDerivAt (variedWitness compact)
      ((if compact then (27 / 64 : ℂ) else (192 / 625 : ℂ)) * Complex.I) 0 := by
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt
  have hquarter : HasDerivAt
      (fun t : ℝ => (1 / 2 : ℂ) *
        star (Complex.exp ((t : ℂ) * Complex.I) * (1 / 2 : ℂ)))
      (-(Complex.I / 4)) 0 := by
    convert (((hid.mul_const Complex.I).cexp.mul_const (1 / 2 : ℂ)).star.const_mul
      (1 / 2 : ℂ)) using 1
    norm_num [Complex.star_def]
    ring
  cases compact
  · have hpow := ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).add hquarter).pow 3
    have hinv := (hasDerivAt_inv (x := (125 / 64 : ℂ)) (by norm_num)).scomp_of_eq
      (0 : ℝ) hpow (by norm_num)
    have h := hinv.sub_const (64 / 125 : ℂ)
    convert h using 1 <;>
      first
      | (funext t; norm_num [variedWitness, phaseWitness, producedAfter_one_value,
          Function.comp_def])
      | norm_num [smul_eq_mul]
    all_goals ring
  · have h := (((hasDerivAt_const (0 : ℝ) (1 : ℂ)).sub hquarter).pow 3).sub_const
      (27 / 64 : ℂ)
    convert h using 1 <;>
      first
      | (funext t; norm_num [variedWitness, phaseWitness, producedAfter_one_value])
      | norm_num
    all_goals ring

/-- The calculated derivative gives actual nonzero first-event witnesses
for input phases arbitrarily close to one, on both signed branches. -/
-- Review role: BRIDGE | PhaseWitnessVariation.variedWitness_nonzero_near
theorem variedWitness_nonzero_near (compact : Bool) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < |t| ∧ |t| < ε ∧ variedWitness compact t ≠ 0 := by
  apply exists_punctured_nonzero_near_of_derivative (variedWitness compact)
    (variedWitness_zero compact) (variedWitness_hasDerivAt compact) _ ε hε
  cases compact <;> norm_num

end Drk.FPL.PhaseWitnessVariation
