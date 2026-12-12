import Drk.Papers.NoFreeParameters.ActualBoundaryScalarReadout
import Drk.Papers.NoFreeParameters.ActualBoundaryPhasePlane
import Drk.Papers.NoFreeParameters.ProducedPhaseCharacter

/-!
The first spatial derivative of the literal produced marker determines its
horizontal nullspace. This derivative is taken after the actual section is
produced; no differentiation of an unspecified presentation limit occurs.
The same kernel and half-radius probe are retained on both signed branches.

Exact kernel transport preserves this nullspace. The later normal-plane
reconstruction can therefore use the maintained real metric and this boundary
datum, without assuming the desired phase-plane covariance. The kernel here
is the constructed complex CH2/CP2 kernel; its real-rank-two readout is not a
field-neutral rank assertion or a quaternionic/octonionic exclusion.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualBoundaryJetDescent

open Matrix KernelJetCarrier KernelSectionTransport GlobalReturnSuccessor
open IntrinsicPhaseSuccessor ProducedBoundaryResponse ActualBoundaryScalarReadout
open ActualSuccessorCovariance ActualPhaseResponseLine
open ActualBoundaryPhasePlane ActualGeneratorSector
open ProducedPhaseReconstruction ProducedPhaseCharacter

variable {compact : Bool} {Index : Type*}

/-- The raw spatial jet of the half-anchor section, with its probe varied. -/
-- Review role: SUPPORT | ActualBoundaryJetDescent.markerJet
def markerJet (compact : Bool) (q v : Vec) : ℂ :=
  deriv (fun t : ℝ => kernel compact 3
    ((1 / 2 : ℂ) • (q + t • v)) ((1 / 2 : ℂ) • q)) 0

private theorem kernel_swap (compact : Bool) (z w : Vec) :
    kernel compact 3 z w = star (kernel compact 3 w z) := by
  have hov : overlap z w = star (overlap w z) := by
    simp [overlap, mul_comm]
  cases compact <;> simp [kernel, hov]

/-- Calculate the actual spatial derivative by conjugating the already
computed label derivative of the same Hermitian kernel. -/
-- Review role: MAIN | ActualBoundaryJetDescent.markerJet_formula
theorem markerJet_formula {q : Vec}
    (hq : ∑ i, Complex.normSq (q i) = 1) (v : Vec) :
    markerJet compact q v = -(scalarVelocity compact : ℂ) * overlap v q := by
  have hc : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have h := (half_marker_curve_derivative (compact := compact) hq (by simp) hc).star
  have hov : star (overlap q v) = overlap v q := by simp [overlap, mul_comm]
  have heq : (fun t : ℝ => kernel compact 3 ((1 / 2 : ℂ) • (q + t • v))
      ((1 / 2 : ℂ) • q)) =
      (fun t : ℝ => star (kernel compact 3 ((1 / 2 : ℂ) • q)
        ((1 / 2 : ℂ) • (q + t • v)))) := by
    funext t
    exact kernel_swap compact _ _
  rw [markerJet, heq, h.deriv]
  simp [hov]

/-- No normalization is discarded: its calculated nonzero coefficient
makes the nullspace precisely the horizontal distribution. -/
-- Review role: MAIN | ActualBoundaryJetDescent.markerJet_zero_iff_horizontal
theorem markerJet_zero_iff_horizontal {q : Vec}
    (hq : ∑ i, Complex.normSq (q i) = 1) (v : Vec) :
    markerJet compact q v = 0 ↔ Horizontal q v := by
  rw [markerJet_formula hq]
  have hn : -(scalarVelocity compact : ℂ) ≠ 0 := by
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (scalarVelocity_nonzero compact))
  simp only [mul_eq_zero, hn, false_or, Horizontal]

/-- The first jet of literal indexed successor content, not a replacement section. -/
-- Review role: SUPPORT | ActualBoundaryJetDescent.actualJet
def actualJet (s : State compact Index) (v : Vec) : ℂ :=
  deriv (fun t : ℝ =>
    ((((gluedProposal compact (Option Index)).successor
      (ActualBoundaryMarker.enrich s)).content none : Section)
      ((1 / 2 : ℂ) • (producedAnchor s + t • v)))) 0

-- Review role: BRIDGE | ActualBoundaryJetDescent.actualJet_eq
theorem actualJet_eq (s : State compact Index) (v : Vec) :
    actualJet s v = markerJet compact (producedAnchor s) v := by
  simp only [actualJet, ActualBoundaryMarker.produced_content, kernelSection, markerJet]

/-- The horizontal datum is recovered from the same actual successor section. -/
-- Review role: MAIN | ActualBoundaryJetDescent.actualJet_zero_iff_horizontal
theorem actualJet_zero_iff_horizontal {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (v : Vec) :
    actualJet s v = 0 ↔ Horizontal (producedAnchor s) v := by
  rw [actualJet_eq]
  exact markerJet_zero_iff_horizontal (producedAnchor_normSq hs) v

/-- On the complex normal carrier the same spatial jet reads its coefficient.
This is the geometric-to-scalar identification, with its original scale. -/
-- Review role: MAIN | ActualBoundaryJetDescent.markerJet_on_complex_line
theorem markerJet_on_complex_line {q : Vec}
    (hq : ∑ i, Complex.normSq (q i) = 1) (c : ℂ) :
    markerJet compact q (c • q) = -(scalarVelocity compact : ℂ) * c := by
  have hu : overlap q q = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hq
    simpa [overlap, Complex.normSq_eq_conj_mul_self, mul_comm] using h
  have hc : overlap (c • q) q = c * overlap q q := by
    simp only [overlap, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    ring
  rw [markerJet_formula hq, hc, hu, mul_one]

/-- In particular the actual phase response is detected by the same jet. -/
-- Review role: MAIN | ActualBoundaryJetDescent.actualJet_response
theorem actualJet_response {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    actualJet s (responseVector s) = -(scalarVelocity compact : ℂ) * Complex.I := by
  rw [actualJet_eq, actual_response_is_vertical hs]
  exact markerJet_on_complex_line (producedAnchor_normSq hs) Complex.I

/-- A real-linear coordinate transport suffices when it preserves the exact
kernel; complex linearity is not separately required for this implication. -/
-- Review role: MAIN | ActualBoundaryJetDescent.markerJet_transport
theorem markerJet_transport (U : Vec ≃ₗ[ℝ] Vec)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (q v : Vec) : markerJet compact (U q) (U v) = markerJet compact q v := by
  have hhalf (x : Vec) : U ((1 / 2 : ℂ) • x) = (1 / 2 : ℂ) • U x := by
    have heq (y : Vec) : (1 / 2 : ℂ) • y = (1 / 2 : ℝ) • y := by
      ext i
      simp [Complex.real_smul]
    rw [heq, map_smul, ← heq]
  unfold markerJet
  congr 1
  funext t
  rw [← map_smul, ← map_add, ← hhalf, ← hhalf]
  exact hkernel _ _

/-- Exact kernel symmetry supplies preservation of the calculated horizontal
nullspace at unit boundary labels, before any plane readout is supplied. -/
-- Review role: BRIDGE | ActualBoundaryJetDescent.horizontal_transport_of_kernel
theorem horizontal_transport_of_kernel (U : Vec ≃ₗ[ℝ] Vec)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    {q : Vec} (hq : ∑ i, Complex.normSq (q i) = 1)
    (hUq : ∑ i, Complex.normSq ((U q) i) = 1) (v : Vec) :
    Horizontal q v ↔ Horizontal (U q) (U v) := by
  rw [← markerJet_zero_iff_horizontal (compact := compact) hq,
    ← markerJet_zero_iff_horizontal (compact := compact) hUq,
    markerJet_transport U hkernel]

/-- The implemented unitary transport calculates the jet identity directly. -/
-- Review role: BRIDGE | ActualBoundaryJetDescent.markerJet_unitary
theorem markerJet_unitary (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (q v : Vec) :
    markerJet compact (U.mulVec q) (U.mulVec v) = markerJet compact q v := by
  unfold markerJet
  congr 1
  funext t
  rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← Matrix.mulVec_smul,
    ← Matrix.mulVec_smul]
  exact kernel_unitary_invariant compact 3 U hU _ _

/-- Entire input transport gives the same boundary datum at the actual output. -/
-- Review role: MAIN | ActualBoundaryJetDescent.actualJet_transport
theorem actualJet_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (v : Vec) :
    actualJet (transportState compact Index U s) (U.mulVec v) = actualJet s v := by
  rw [actualJet_eq, actualJet_eq, producedAnchor_transport U hU hs]
  exact markerJet_unitary U hU _ _

/-- The actual phase plane is reconstructed solely from the zero directions
of the actual produced-section differential and the maintained real metric. -/
-- Review role: MAIN | ActualBoundaryJetDescent.actualPlane_from_jet_nullspace
theorem actualPlane_from_jet_nullspace {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (v : Vec) :
    v ∈ actualPlane s ↔ ∀ w, actualJet s w = 0 → realPairing v w = 0 := by
  rw [actualPlane_eq_phasePlane hs, mem_phasePlane_iff_normal (producedAnchor_normSq hs)]
  simp only [actualJet_zero_iff_horizontal hs]

/-- Equal zero-direction data suffice even when every other state field
differs; equal section values or equal output states are not assumed. -/
-- Review role: MAIN | ActualBoundaryJetDescent.actualPlane_descends_jet_nullspace
theorem actualPlane_descends_jet_nullspace {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (hnull : ∀ v, actualJet s v = 0 ↔ actualJet t v = 0) :
    actualPlane s = actualPlane t := by
  ext v
  simp only [actualPlane_from_jet_nullspace hs, actualPlane_from_jet_nullspace ht, hnull]

/-- Exact kernel symmetry calculates horizontal preservation, so a real
metric symmetry fixing the boundary point preserves the actual phase plane.
No plane-invariance or complex-linearity premise is introduced. -/
-- Review role: MAIN | ActualBoundaryJetDescent.actualPlane_preserved_of_kernel_boundary
theorem actualPlane_preserved_of_kernel_boundary {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor s) {v : Vec} :
    v ∈ actualPlane s ↔ U v ∈ actualPlane s := by
  apply actualPlane_preserved_boundary hs U hmetric
  intro x
  have hunit : ∑ i, Complex.normSq ((U (producedAnchor s)) i) = 1 := by
    rw [hq]
    exact producedAnchor_normSq hs
  simpa only [hq] using horizontal_transport_of_kernel U hkernel
    (producedAnchor_normSq hs) hunit x

/-- Every complex scalar has exactly one representative in the actual
normal phase plane under this unscaled produced-section readout. -/
-- Review role: MAIN | ActualBoundaryJetDescent.actualJet_bijective_on_plane
theorem actualJet_bijective_on_plane {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (z : ℂ) :
    ∃! v : actualPlane s, actualJet s v = z := by
  let c : ℂ := -(scalarVelocity compact : ℂ)
  have hc : c ≠ 0 := neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (scalarVelocity_nonzero compact))
  have hmem : (z / c) • producedAnchor s ∈ actualPlane s := by
    rw [actualPlane_eq_phasePlane hs]
    exact mem_phasePlane_iff_complex_multiple.mpr ⟨z / c, rfl⟩
  refine ⟨⟨(z / c) • producedAnchor s, hmem⟩, ?_, ?_⟩
  · change actualJet s ((z / c) • producedAnchor s) = z
    rw [actualJet_eq, markerJet_on_complex_line (producedAnchor_normSq hs)]
    change c * (z / c) = z
    field_simp
  · intro v hv
    have hm : (v : Vec) ∈ phasePlane (producedAnchor s) := by
      simpa only [actualPlane_eq_phasePlane hs] using v.property
    obtain ⟨a, ha⟩ := mem_phasePlane_iff_complex_multiple.mp hm
    have heval : actualJet s v = c * a := by
      rw [← ha, actualJet_eq, markerJet_on_complex_line (producedAnchor_normSq hs)]
    have ha' : a = z / c := by
      rw [heval] at hv
      apply (eq_div_iff hc).mpr
      simpa only [mul_comm] using hv
    apply Subtype.ext
    change (v : Vec) = (z / c) • producedAnchor s
    rw [← ha, ha']

/-- The original signed determinant decoder, evaluated on this geometric
plane, is its complex coordinate multiplied by the actual carried phase. -/
-- Review role: BRIDGE | ActualBoundaryJetDescent.determinant_readout_on_plane
theorem determinant_readout_on_plane {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (c : ℂ) :
    -(columns s.direction (c • producedAnchor s)).det = c * decodedPhase s := by
  have hscale : (columns s.direction (c • producedAnchor s)).det =
      c * (columns s.direction (producedAnchor s)).det := by
    simp only [columns, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    ring
  have hdet : (columns s.direction (producedAnchor s)).det = -s.phase :=
    actual_cross_determinant compact Index hs
  rw [hscale, hdet, decodedPhase_eq hs]
  ring

/-- The old scalar decoder and the new spatial jet are explicitly linked
on the SAME actual plane. Both factors are nonzero; no new scalar target is
substituted for the previously calculated phase readout. -/
-- Review role: MAIN | ActualBoundaryJetDescent.actualJet_matches_determinant_readout
theorem actualJet_matches_determinant_readout {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {v : Vec} (hv : v ∈ actualPlane s) :
    decodedPhase s * actualJet s v = -(scalarVelocity compact : ℂ) *
      (-(columns s.direction v).det) := by
  rw [actualPlane_eq_phasePlane hs] at hv
  obtain ⟨c, rfl⟩ := mem_phasePlane_iff_complex_multiple.mp hv
  rw [actualJet_eq, markerJet_on_complex_line (producedAnchor_normSq hs),
    determinant_readout_on_plane hs]
  ring

/-- Reconstruction and the scalar readout hold at every renewed event of
the same admitted history, with its actual retained marker content. -/
-- Review role: BRIDGE | ActualBoundaryJetDescent.recursive_plane_reconstruction
theorem recursive_plane_reconstruction {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (r : ℕ) :
    let x := ((gluedProposal compact Index).successor^[r]) s
    (∀ v, v ∈ actualPlane x ↔ ∀ w, actualJet x w = 0 → realPairing v w = 0) ∧
      (∀ z : ℂ, ∃! v : actualPlane x, actualJet x v = z) := by
  have hx := Drk.DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
    (gluedDomain compact Index) (glued_branch compact Index) hs r
  exact ⟨actualPlane_from_jet_nullspace hx, actualJet_bijective_on_plane hx⟩

end Drk.FPL.ActualBoundaryJetDescent
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
