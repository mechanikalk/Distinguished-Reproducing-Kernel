import Drk.Papers.NoFreeParameters.IntrinsicPhaseSuccessor

/-!
Recover the carried determinant phase from the SAME produced section and the
prior anchor in the implemented CH2/CP2 successor. Spatial first jets decode
the section label; the calculated return identifies its nonzero axial marker
with the produced anchor. Their signed cross-event determinant recovers δ.

The decoded entering frame [u,-u'] and the reconstructed successor frame both
have determinant δ. The shared transport has determinant ONE. No equality
between these different determinants is imposed. Arbitrary other indexed
content is retained. This is a per-transition calculation in the constructed
C2 realization, not universal dimension selection or recovery from a produced
section alone without its prior anchor. The spatial probe is not cycle time.
For arbitrary marker coefficients the derivative is local to the explicit
chart section near the origin; no global RKHS membership is asserted. The
half-radius marker used in checks is inside the noncompact ball for a unit anchor.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ProducedPhaseReconstruction

open Matrix GlobalReturnSuccessor IntrinsicPhaseSuccessor
open KernelJetCarrier KernelSectionTransport CarriedAnchorFrame

/-- Decode the label using the actual degree-three kernel's first spatial jets. -/
-- Review role: SUPPORT | ProducedPhaseReconstruction.labelFromSection
def labelFromSection (f : Section) : Vec := fun j =>
  (1 / 3 : ℂ) * star (deriv
    (fun t : ℝ => f (t • ((Pi.single j (1 : ℂ)) : Vec))) 0)

/-- Undo the retained marker's known nonzero label coefficient. This does not
rescale the maintained kernel or any produced section. -/
-- Review role: SUPPORT | ProducedPhaseReconstruction.directionFromSection
def directionFromSection (r : ℂ) (f : Section) : Vec := r⁻¹ • labelFromSection f

/-- Two vectors as ordered complex columns. -/
-- Review role: SUPPORT | ProducedPhaseReconstruction.columns
def columns (u v : Vec) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![u 0, v 0; u 1, v 1]

/-- The minus sign follows the implemented u'=-companion(δ,u) return. -/
-- Review role: SUPPORT | ProducedPhaseReconstruction.phaseFromProduced
def phaseFromProduced (u : Vec) (r : ℂ) (f : Section) : ℂ :=
  -(columns u (directionFromSection r f)).det

/-- The entering frame reconstructed using its anchor and the produced section. -/
-- Review role: SUPPORT | ProducedPhaseReconstruction.decodedFrame
def decodedFrame (u : Vec) (r : ℂ) (f : Section) : Matrix (Fin 2) (Fin 2) ℂ :=
  columns u (-directionFromSection r f)

/-- The successor frame uses both quantities decoded at this transition. -/
-- Review role: SUPPORT | ProducedPhaseReconstruction.reconstructedSuccessorFrame
def reconstructedSuccessorFrame (u : Vec) (r : ℂ) (f : Section) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  frame (phaseFromProduced u r f) (directionFromSection r f)

/-- Both signed kernel branches have the same first spatial derivative at zero. -/
-- Review role: BRIDGE | ProducedPhaseReconstruction.kernel_section_spatial_derivative
theorem kernel_section_spatial_derivative (compact : Bool) (w v : Vec) :
    HasDerivAt (fun t : ℝ => kernelSection compact 3 w (t • v))
      (3 * overlap v w) 0 := by
  have hleft (t : ℝ) : overlap (t • v) w = (t : ℂ) * overlap v w := by
    simp [overlap, Complex.real_smul, mul_assoc]
    ring
  have heq : (fun t : ℝ => kernelSection compact 3 w (t • v)) =
      (fun t : ℝ => kernel compact 3 v (t • w)) := by
    funext t
    simp only [kernelSection, kernel, hleft, overlap_real_smul_right]
  rw [heq]
  exact kernel_first_derivative compact 3 v w

/-- The label is calculated uniquely from the section function itself. -/
-- Review role: BRIDGE | ProducedPhaseReconstruction.labelFromSection_kernelSection
theorem labelFromSection_kernelSection (compact : Bool) (w : Vec) :
    labelFromSection (kernelSection compact 3 w) = w := by
  ext j
  rw [labelFromSection, (kernel_section_spatial_derivative compact w
    ((Pi.single j (1 : ℂ)) : Vec)).deriv]
  simp [overlap, Pi.single_apply]

-- Review role: BRIDGE | ProducedPhaseReconstruction.directionFromSection_kernelSection
theorem directionFromSection_kernelSection (compact : Bool) (u : Vec)
    {r : ℂ} (hr : r ≠ 0) :
    directionFromSection r (kernelSection compact 3 (r • u)) = u := by
  rw [directionFromSection, labelFromSection_kernelSection, smul_smul,
    inv_mul_cancel₀ hr, one_smul]

/-- The signed cross determinant is exactly the entering-frame determinant. -/
-- Review role: BRIDGE | ProducedPhaseReconstruction.decodedFrame_det
theorem decodedFrame_det (u : Vec) (r : ℂ) (f : Section) :
    (decodedFrame u r f).det = phaseFromProduced u r f := by
  simp only [decodedFrame, phaseFromProduced, columns, Matrix.det_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply]
  ring

/-- A scalar multiple cannot complete a nonzero two-column determinant. -/
-- Review role: SUPPORT | ProducedPhaseReconstruction.collinear_columns_det_zero
theorem collinear_columns_det_zero (u : Vec) (a : ℂ) :
    (columns u (a • u)).det = 0 := by
  simp only [columns, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
  ring

/-- A nonzero alternating pairing rules out scalar collinearity. -/
-- Review role: BRIDGE | ProducedPhaseReconstruction.nonzero_determinant_forces_noncollinearity
theorem nonzero_determinant_forces_noncollinearity (u v : Vec)
    (hdet : (columns u v).det ≠ 0) : ¬ ∃ a : ℂ, v = a • u := by
  rintro ⟨a, rfl⟩
  exact hdet (collinear_columns_det_zero u a)

/-- Reconstruction of a nonzero phase forces the decoded direction off the
entering anchor line. This does not assert growth of the output label span. -/
-- Review role: BRIDGE | ProducedPhaseReconstruction.reconstructed_phase_forces_noncollinearity
theorem reconstructed_phase_forces_noncollinearity (u : Vec) (r δ : ℂ)
    (f : Section) (hδ : δ ≠ 0) (hphase : phaseFromProduced u r f = δ) :
    ¬ ∃ a : ℂ, directionFromSection r f = a • u := by
  apply nonzero_determinant_forces_noncollinearity
  intro hzero
  have h := hphase
  rw [phaseFromProduced, hzero, neg_zero] at h
  exact hδ h.symm

/-- Compute the alternating pairing of the actual entering and produced
anchors directly. No retained marker section is needed for this identity. -/
-- Review role: BRIDGE | ProducedPhaseReconstruction.actual_cross_determinant
theorem actual_cross_determinant (compact : Bool) (Index : Type*)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    (columns s.direction ((gluedProposal compact Index).successor s).direction).det =
      -s.phase := by
  have hdir : ((gluedProposal compact Index).successor s).direction =
      -companion s.phase s.direction := own_direction hs.2.2
  calc
    _ = -(frame s.phase s.direction).det := by
      rw [hdir]
      simp only [columns, frame, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply]
      ring
    _ = -s.phase := by rw [frame_det s.phase hs.2.2]

/-- Admission supplies a unit phase; the calculated cross determinant then
forces the actual successor anchor outside the entering complex line. -/
-- Review role: BRIDGE | ProducedPhaseReconstruction.actual_successor_transverse
theorem actual_successor_transverse (compact : Bool) (Index : Type*)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    ¬ ∃ a : ℂ,
      ((gluedProposal compact Index).successor s).direction = a • s.direction := by
  apply nonzero_determinant_forces_noncollinearity
  rw [actual_cross_determinant compact Index hs, neg_ne_zero]
  intro hzero
  have hunit := hs.2.1
  rw [hzero, norm_zero] at hunit
  exact zero_ne_one hunit

/-- The selected indexed marker is transported by the same return as the
anchor. No admission, output-identification, or mixing premise is required. -/
-- Review role: BRIDGE | ProducedPhaseReconstruction.actual_marker_section
theorem actual_marker_section (compact : Bool) (Index : Type*)
    {s : State compact Index} (i : Index) (r : ℂ)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction)) :
    (((gluedProposal compact Index).successor s).content i : Section) =
      kernelSection compact 3 (r • ((gluedProposal compact Index).successor s).direction) := by
  change pullback (sharedReturn s.phase s.direction) (s.content i : Section) = _
  rw [hsection, pullback_section, Matrix.mulVec_smul]
  rfl

/-- Decode the actual successor anchor from its retained marker section. -/
-- Review role: BRIDGE | ProducedPhaseReconstruction.actual_direction_from_section
theorem actual_direction_from_section (compact : Bool) (Index : Type*)
    {s : State compact Index} (i : Index) {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction)) :
    directionFromSection r
      (((gluedProposal compact Index).successor s).content i : Section) =
        ((gluedProposal compact Index).successor s).direction := by
  rw [actual_marker_section compact Index i r hsection]
  exact directionFromSection_kernelSection compact _ hr

/-- The decoded section direction is the same transverse actual successor;
the marker is required only to identify this particular section readout. -/
-- Review role: BRIDGE | ProducedPhaseReconstruction.actual_decoded_direction_transverse
theorem actual_decoded_direction_transverse (compact : Bool) (Index : Type*)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (i : Index)
    {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction)) :
    ¬ ∃ a : ℂ, directionFromSection r
      (((gluedProposal compact Index).successor s).content i : Section) = a • s.direction := by
  rw [actual_direction_from_section compact Index i hr hsection]
  exact actual_successor_transverse compact Index hs

/-- The decoded entering frame equals the actual source's carried frame. -/
-- Review role: BRIDGE | ProducedPhaseReconstruction.actual_decoded_frame
theorem actual_decoded_frame (compact : Bool) (Index : Type*)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (i : Index)
    {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction)) :
    decodedFrame s.direction r
      (((gluedProposal compact Index).successor s).content i : Section) =
        frame s.phase s.direction := by
  rw [decodedFrame, actual_direction_from_section compact Index i hr hsection]
  have hdir : ((gluedProposal compact Index).successor s).direction =
      -companion s.phase s.direction := own_direction hs.2.2
  rw [hdir, neg_neg]
  rfl

/-- The input determinant phase is recovered from the actual produced content
and prior anchor; it is not supplied as an output identity. -/
-- Review role: BRIDGE | ProducedPhaseReconstruction.actual_phase_from_produced
theorem actual_phase_from_produced (compact : Bool) (Index : Type*)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (i : Index)
    {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction)) :
    phaseFromProduced s.direction r
      (((gluedProposal compact Index).successor s).content i : Section) = s.phase := by
  rw [← decodedFrame_det, actual_decoded_frame compact Index hs i hr hsection]
  exact frame_det s.phase hs.2.2

/-- Decoding also rebuilds the actual successor frame, not only its determinant. -/
-- Review role: BRIDGE | ProducedPhaseReconstruction.actual_reconstructed_successor_frame
theorem actual_reconstructed_successor_frame (compact : Bool) (Index : Type*)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (i : Index)
    {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction)) :
    reconstructedSuccessorFrame s.direction r
      (((gluedProposal compact Index).successor s).content i : Section) =
      frame ((gluedProposal compact Index).successor s).phase
        ((gluedProposal compact Index).successor s).direction := by
  rw [reconstructedSuccessorFrame, actual_phase_from_produced compact Index hs i hr hsection,
    actual_direction_from_section compact Index i hr hsection]
  rfl

/-- The successor's decoded frame has determinant δ, while the common matrix
transport has determinant one. They are different objects in one return. -/
-- Review role: BRIDGE | ProducedPhaseReconstruction.actual_frame_and_transport_determinants
theorem actual_frame_and_transport_determinants (compact : Bool) (Index : Type*)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (i : Index)
    {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction)) :
    (decodedFrame s.direction r
      (((gluedProposal compact Index).successor s).content i : Section)).det = s.phase ∧
    (reconstructedSuccessorFrame s.direction r
      (((gluedProposal compact Index).successor s).content i : Section)).det = s.phase ∧
    (stateGenerator s).det = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [decodedFrame_det]
    exact actual_phase_from_produced compact Index hs i hr hsection
  · rw [actual_reconstructed_successor_frame compact Index hs i hr hsection]
    have hnext := glued_step_admitted compact Index hs
    exact frame_det _ hnext.2.2
  · exact sharedReturn_det_one s.phase s.direction hs.2.1 hs.2.2

end Drk.FPL.ProducedPhaseReconstruction
