import Drk.Papers.NoFreeParameters.ActualPrimitiveRealTransport

/-!
The primitive real line is the intersection of the actual radial/phase plane
with the maintained-metric orthogonal complement of its produced radial vector.
Consequently preserving the literal marker jet's nullspace, the metric, and
the produced boundary point preserves this line without preserving the complex
jet value or the exact complex kernel. Orientation reversal is allowed.

The plane and its nonzero primitive vector are still those calculated from
the actual complex CH2/CP2 successor. This is a weaker boundary transport
criterion for that same readout, not a field-neutral identification of an
H/O primitive layer. No fixedness of the full input is required.
-/

noncomputable section
namespace Drk.FPL.PrimitiveLineFromBoundaryJet
open GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ActualPrimitiveContraction ActualPhaseResponseLine ProducedBoundaryResponse
open ActualBoundaryPhasePlane ActualBoundaryJetDescent ActualBoundaryPlaneExtension
open ActualBoundaryScalarReadout ActualGeneratorSector

variable {compact : Bool} {Index : Type*} {s : State compact Index}

private theorem pairing_combination (a b : ℝ) (v w q : Vec) :
    realPairing (a • v + b • w) q = a * realPairing v q + b * realPairing w q := by
  simp [realPairing, overlap, Fin.sum_univ_two, Complex.real_smul, Complex.mul_re]
  ring

private theorem pairing_real_smul (a : ℝ) (v q : Vec) :
    realPairing (a • v) q = a * realPairing v q := by
  simpa using pairing_combination a 0 v v q

private theorem primitive_span_response (hs : GluedAdmitted compact Index s) :
    Submodule.span ℝ {primitiveVector s} = responseLine s := by
  rw [primitiveVector_eq_response hs,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℝ) ≠ 0))]
  rfl

/-- The unhalved primitive contraction spans exactly the tangential line in
the actual two-dimensional real normal plane. -/
-- Review role: MAIN | PrimitiveLineFromBoundaryJet.primitive_line_iff_plane_radial_orthogonal
theorem primitive_line_iff_plane_radial_orthogonal (hs : GluedAdmitted compact Index s)
    {v : Vec} :
    v ∈ Submodule.span ℝ {primitiveVector s} ↔
      v ∈ actualPlane s ∧ realPairing v (producedAnchor s) = 0 := by
  rw [primitive_span_response hs]
  constructor
  · intro hv
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    constructor
    · apply Submodule.mem_span_pair.mpr
      exact ⟨0, b, by simp⟩
    · rw [pairing_real_smul]
      have hzero : realPairing (responseVector s) (producedAnchor s) = 0 :=
        (actual_contact_response hs).2
      rw [hzero, mul_zero]
  · rintro ⟨hv, horth⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
    have hnorm : realPairing (producedAnchor s) (producedAnchor s) = 1 := by
      simpa [realPairing, overlap, Fin.sum_univ_two, Complex.normSq_apply,
        Complex.mul_re] using producedAnchor_normSq hs
    have hzero : realPairing (responseVector s) (producedAnchor s) = 0 :=
      (actual_contact_response hs).2
    rw [pairing_combination, hnorm, hzero] at horth
    have ha : a = 0 := by simpa using horth
    subst a
    apply Submodule.mem_span_singleton.mpr
    exact ⟨b, by simp⟩

/-- Jet-nullspace, metric, and radial-boundary preservation suffice for the
unoriented primitive line. Complex-kernel equality and primitive-vector
fixedness are not required. -/
-- Review role: MAIN | PrimitiveLineFromBoundaryJet.primitiveLine_preserved_of_jet_nullspace
theorem primitiveLine_preserved_of_jet_nullspace
    (hs : GluedAdmitted compact Index s) (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hnull : ∀ x, actualJet s (U x) = 0 ↔ actualJet s x = 0)
    (hq : U (producedAnchor s) = producedAnchor s)
    {v : Vec} (hv : v ∈ Submodule.span ℝ {primitiveVector s}) :
    U v ∈ Submodule.span ℝ {primitiveVector s} := by
  obtain ⟨hvplane, hvorth⟩ := (primitive_line_iff_plane_radial_orthogonal hs).mp hv
  apply (primitive_line_iff_plane_radial_orthogonal hs).mpr
  refine ⟨(actualPlane_preserved_of_jet_nullspace hs U hmetric hnull).mp hvplane, ?_⟩
  rw [← hq, hmetric, hvorth]

end Drk.FPL.PrimitiveLineFromBoundaryJet
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
