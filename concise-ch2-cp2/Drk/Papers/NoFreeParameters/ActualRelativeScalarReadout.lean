import Drk.Papers.NoFreeParameters.ActualRelativePhaseGenerator
import Drk.Papers.NoFreeParameters.ActualBoundaryPlaneExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Identify the actual phase-relative comparison with scalar phase transport on
the entire produced radial/phase plane, through the already calculated raw
marker jet. Both comparison matrices come from actual successor states;
the decoder is the existing bijection on the same actual plane.

The relative quarter acts as i and has square -I on this plane. This is not
the one-step return Q: Q sends the produced anchor horizontally to -u, while
the phase-relative comparison rotates its radial/phase plane. No field-neutral
identification, quaternionic exclusion, or descent to the spatial compact
base is asserted. Arbitrary retained indexed content remains in the state.
-/

noncomputable section
namespace Drk.FPL.ActualRelativeScalarReadout

open Matrix GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ProducedBoundaryResponse ActualBoundaryScalarReadout ActualBoundaryPhasePlane
open ActualBoundaryJetDescent ActualBoundaryPlaneExtension ActualRelativePhaseGenerator

variable {compact : Bool} {Index : Type*} {s : State compact Index}

/-- The calculated output weight extends to every vector of the SAME actual
plane by complex linearity of the actual comparison matrix. -/
-- Review role: MAIN | ActualRelativeScalarReadout.comparison_on_plane
theorem comparison_on_plane (hs : GluedAdmitted compact Index s)
    {v : Vec} (hv : v ∈ actualPlane s) (t : ℝ) :
    (comparison s t).mulVec v = Complex.exp ((t : ℂ) * Complex.I) • v := by
  rw [actualPlane_eq_phasePlane hs] at hv
  obtain ⟨c, rfl⟩ := mem_phasePlane_iff_complex_multiple.mp hv
  rw [Matrix.mulVec_smul, comparison_on_output hs]
  simp only [smul_smul]
  rw [mul_comm]

/-- The comparison therefore preserves the entire calculated plane, not
merely the orbit of its produced anchor. -/
-- Review role: BRIDGE | ActualRelativeScalarReadout.comparison_preserves_plane
theorem comparison_preserves_plane (hs : GluedAdmitted compact Index s)
    {v : Vec} (hv : v ∈ actualPlane s) (t : ℝ) :
    (comparison s t).mulVec v ∈ actualPlane s := by
  rw [comparison_on_plane hs hv, actualPlane_eq_phasePlane hs]
  rw [actualPlane_eq_phasePlane hs] at hv
  obtain ⟨c, rfl⟩ := mem_phasePlane_iff_complex_multiple.mp hv
  exact mem_phasePlane_iff_complex_multiple.mpr ⟨_, (smul_smul _ _ _).symm⟩

private theorem markerJet_complex_smul {q : Vec}
    (hq : ∑ i, Complex.normSq (q i) = 1) (c : ℂ) (v : Vec) :
    markerJet compact q (c • v) = c * markerJet compact q v := by
  rw [markerJet_formula hq, markerJet_formula hq]
  simp only [overlap, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Keep the produced marker and its probe base fixed; transporting its
spatial argument by the actual comparison multiplies the raw jet by exp(it).
The original nonzero marker scale is retained. -/
-- Review role: MAIN | ActualRelativeScalarReadout.markerJet_comparison
theorem markerJet_comparison (hs : GluedAdmitted compact Index s)
    {v : Vec} (hv : v ∈ actualPlane s) (t : ℝ) :
    markerJet compact (producedAnchor s) ((comparison s t).mulVec v) =
      Complex.exp ((t : ℂ) * Complex.I) * markerJet compact (producedAnchor s) v := by
  rw [comparison_on_plane hs hv]
  exact markerJet_complex_smul (producedAnchor_normSq hs) _ _

/-- The same scalar law concerns the jet of literal indexed successor
content, through the existing actual-section identification. -/
-- Review role: MAIN | ActualRelativeScalarReadout.actualJet_comparison
theorem actualJet_comparison (hs : GluedAdmitted compact Index s)
    {v : Vec} (hv : v ∈ actualPlane s) (t : ℝ) :
    actualJet s ((comparison s t).mulVec v) =
      Complex.exp ((t : ℂ) * Complex.I) * actualJet s v := by
  simp only [actualJet_eq]
  exact markerJet_comparison hs hv t

private theorem quarter_phase :
    Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-- The actual relative quarter is precisely ambient scalar i on this
calculated plane; no such statement is made about the one-step return. -/
-- Review role: MAIN | ActualRelativeScalarReadout.quarter_on_plane
theorem quarter_on_plane (hs : GluedAdmitted compact Index s)
    {v : Vec} (hv : v ∈ actualPlane s) :
    (comparison s (Real.pi / 2)).mulVec v = Complex.I • v := by
  rw [comparison_on_plane hs hv, quarter_phase]

/-- Through the already derived jet BIJECTION the same relative quarter is
the scalar map z ↦ i*z, with no supplied readout or new normalization. -/
-- Review role: MAIN | ActualRelativeScalarReadout.actualJetEquiv_quarter
theorem actualJetEquiv_quarter (hs : GluedAdmitted compact Index s)
    (v : actualPlane s) :
    actualJetEquiv hs
        ⟨(comparison s (Real.pi / 2)).mulVec v,
          comparison_preserves_plane hs v.property (Real.pi / 2)⟩ =
      Complex.I * actualJetEquiv hs v := by
  change actualJet s ((comparison s (Real.pi / 2)).mulVec v) =
    Complex.I * actualJet s v
  rw [actualJet_comparison hs v.property, quarter_phase]

/-- Two applications of the actual relative quarter give -I on the SAME
plane. This square is calculated from its identified action. -/
-- Review role: MAIN | ActualRelativeScalarReadout.quarter_square_on_plane
theorem quarter_square_on_plane (hs : GluedAdmitted compact Index s)
    {v : Vec} (hv : v ∈ actualPlane s) :
    (comparison s (Real.pi / 2)).mulVec
      ((comparison s (Real.pi / 2)).mulVec v) = -v := by
  rw [quarter_on_plane hs (comparison_preserves_plane hs hv _),
    quarter_on_plane hs hv, smul_smul, Complex.I_mul_I, neg_one_smul]

end Drk.FPL.ActualRelativeScalarReadout
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
