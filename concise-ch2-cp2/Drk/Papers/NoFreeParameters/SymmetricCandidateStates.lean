import Drk.Papers.NoFreeParameters.IntrinsicCompanionSelection
import Drk.Papers.NoFreeParameters.KernelSectionTransport

/-!
Symmetric test packets for both signed canonical kernels in variable complex
dimension. The maintained kernel, determinant phase, unit coordinate anchor,
and every indexed axis section remain explicit fields. The section coefficients
are arbitrary; no indexed content is discarded to obtain input symmetry.

These are proposed packets, not a theorem of generic admission. The common
matrix transport is an explicit comparison operation, not a declared closure
successor. Its determinant-one anchor stabilizer fixes the entire packet.
A nonzero transverse response would then distinguish allowed presentations
in dimensions greater than two if the actual construction supplies the
corresponding output symmetry. The final actual-output endpoint keeps that
covariance calculation explicit. No rank, exhaustion, or new datum axiom is
introduced, and no hypothetical matrix defect is identified with kernel drift.
-/

noncomputable section
namespace Drk.FPL.SymmetricCandidateStates

open Matrix KernelJetCarrier KernelSectionTransport IntrinsicCompanionSelection

abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Kernel (n : ℕ) := Vec n → Vec n → ℂ
abbrev Section (n : ℕ) := Vec n → ℂ

/-- Every field of a proposed symmetric test input is retained. -/
-- Review role: SUPPORT | SymmetricCandidateStates.Packet
@[ext] structure Packet (n : ℕ) (Index : Type*) where
  kernelIn : Kernel n
  determinantPhase : ℂ
  anchor : Vec n
  content : Index → Section n

/-- A coordinate anchor; its chosen coordinate exists only in positive dimension. -/
-- Review role: SUPPORT | SymmetricCandidateStates.coordinateAnchor
def coordinateAnchor {n : ℕ} (a : Fin n) : Vec n := Pi.single a 1

/-- The same signed kernel has the canonical exponent n+1 on every packet. -/
-- Review role: SUPPORT | SymmetricCandidateStates.testPacket
def testPacket (compact : Bool) (n : ℕ) (Index : Type*) (δ : ℂ)
    (a : Fin n) (c : Index → ℂ) : Packet n Index where
  kernelIn := kernel compact (n + 1)
  determinantPhase := δ
  anchor := coordinateAnchor a
  content := fun i => kernelSection compact (n + 1) (c i • coordinateAnchor a)

/-- Three retained test sections: the origin and opposite half-axis labels. -/
-- Review role: SUPPORT | SymmetricCandidateStates.threeCoefficients
def threeCoefficients : Fin 3 → ℂ := ![0, 1 / 2, -(1 / 2)]

/-- A concrete packet with unit determinant phase and all three sections. -/
-- Review role: SUPPORT | SymmetricCandidateStates.threeSectionPacket
def threeSectionPacket (compact : Bool) (n : ℕ) (a : Fin n) : Packet n (Fin 3) :=
  testPacket compact n (Fin 3) 1 a threeCoefficients

/-- Transport the whole packet, including its determinant datum and all sections.
For unitary U, functions use inverse-coordinate pullback. The phase field is a
tangent determinant coefficient on both signed branches. -/
-- Review role: SUPPORT | SymmetricCandidateStates.transport
def transport {n : ℕ} {Index : Type*} (U : Matrix (Fin n) (Fin n) ℂ)
    (s : Packet n Index) : Packet n Index where
  kernelIn := fun z w => s.kernelIn (U.conjTranspose.mulVec z) (U.conjTranspose.mulVec w)
  determinantPhase := U.det * s.determinantPhase
  anchor := U.mulVec s.anchor
  content := fun i => pullback U (s.content i)

/-- The nonzero maintained kernel is present in every proposed packet. -/
-- Review role: BRIDGE | SymmetricCandidateStates.packet_kernel_nonzero
theorem packet_kernel_nonzero (compact : Bool) (n : ℕ) (Index : Type*)
    (δ : ℂ) (a : Fin n) (c : Index → ℂ) :
    (testPacket compact n Index δ a c).kernelIn ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [testPacket] at h0

/-- The retained coordinate anchor is unit, hence additional nonzero content. -/
-- Review role: BRIDGE | SymmetricCandidateStates.coordinateAnchor_normSq
theorem coordinateAnchor_normSq {n : ℕ} (a : Fin n) :
    ∑ i, Complex.normSq (coordinateAnchor a i) = 1 := by
  simp [coordinateAnchor, Pi.single_apply]

/-- The label radius is computed from its coefficient, independently of dimension. -/
-- Review role: BRIDGE | SymmetricCandidateStates.axis_label_normSq
theorem axis_label_normSq {n : ℕ} (a : Fin n) (c : ℂ) :
    ∑ i, Complex.normSq ((c • coordinateAnchor a) i) = Complex.normSq c := by
  simp [coordinateAnchor, Pi.single_apply, apply_ite]

/-- Every label of the concrete three-section packet lies strictly inside
the noncompact ball; the same sections are valid compact chart tests. -/
-- Review role: BRIDGE | SymmetricCandidateStates.three_labels_in_ball
theorem three_labels_in_ball {n : ℕ} (a : Fin n) (j : Fin 3) :
    ∑ i, Complex.normSq ((threeCoefficients j • coordinateAnchor a) i) < 1 := by
  rw [axis_label_normSq]
  fin_cases j <;> norm_num [threeCoefficients, Complex.normSq_apply]

-- Review role: BRIDGE | SymmetricCandidateStates.threeSectionPacket_phase_unit
theorem threeSectionPacket_phase_unit (compact : Bool) {n : ℕ} (a : Fin n) :
    ‖(threeSectionPacket compact n a).determinantPhase‖ = 1 := by
  simp [threeSectionPacket, testPacket]

-- Review role: BRIDGE | SymmetricCandidateStates.coordinateAnchor_ne_zero
theorem coordinateAnchor_ne_zero {n : ℕ} (a : Fin n) : coordinateAnchor a ≠ 0 := by
  intro h
  have ha := congrFun h a
  simp [coordinateAnchor] at ha

/-- Every specified axis section is fixed whenever the anchor is fixed.
This algebraic identity does not need unitarity or determinant assumptions. -/
-- Review role: BRIDGE | SymmetricCandidateStates.axis_section_fixed
theorem axis_section_fixed {n : ℕ} (compact : Bool) (p : ℕ)
    (U : Matrix (Fin n) (Fin n) ℂ) (u : Vec n)
    (hfix : U.mulVec u = u) (c : ℂ) :
    pullback U (kernelSection compact p (c • u)) =
      kernelSection compact p (c • u) := by
  rw [pullback_section, Matrix.mulVec_smul, hfix]

/-- Unit determinant fixes the actually retained phase coefficient. -/
-- Review role: BRIDGE | SymmetricCandidateStates.determinantPhase_fixed
theorem determinantPhase_fixed {n : ℕ} {Index : Type*}
    (U : Matrix (Fin n) (Fin n) ℂ) (hdet : U.det = 1) (s : Packet n Index) :
    (transport U s).determinantPhase = s.determinantPhase := by
  simp [transport, hdet]

/-- All packet fields, including arbitrary indexed axis content, are fixed by
the determinant-one anchor stabilizer. Nothing is projected out of the input. -/
-- Review role: BRIDGE | SymmetricCandidateStates.testPacket_stabilizer_fixed
theorem testPacket_stabilizer_fixed (compact : Bool) {n : ℕ} (Index : Type*)
    (δ : ℂ) (a : Fin n) (c : Index → ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (hfix : U.mulVec (coordinateAnchor a) = coordinateAnchor a) :
    transport U (testPacket compact n Index δ a c) = testPacket compact n Index δ a c := by
  apply Packet.ext
  · funext z w
    exact kernel_unitary_invariant compact (n + 1) U.conjTranspose
      (by simpa only [conjTranspose_conjTranspose] using mul_eq_one_comm.mp hU) z w
  · exact determinantPhase_fixed U hdet _
  · exact hfix
  · funext i
    exact axis_section_fixed compact (n + 1) U (coordinateAnchor a) hfix (c i)

/-- In complex dimension one the orthogonal response is zero, for either sign. -/
-- Review role: BRIDGE | SymmetricCandidateStates.dimension_one_transverse_zero
theorem dimension_one_transverse_zero (a : Fin 1) (v : Vec 1) (horth : v a = 0) :
    v = 0 := by
  funext i
  have hi : i = a := Subsingleton.elim _ _
  simpa only [hi] using horth

/-- In dimension two the already derived determinant companion supplies a
concrete nonzero unit transverse vector. This is not an admission theorem. -/
-- Review role: BRIDGE | SymmetricCandidateStates.dimension_two_companion_response
theorem dimension_two_companion_response (δ : ℂ) (hδ : ‖δ‖ = 1) (a : Fin 2) :
    ∃ v : Vec 2, v a = 0 ∧ (∑ i, Complex.normSq (v i) = 1) ∧ v ≠ 0 := by
  let v := CarriedAnchorFrame.companion δ (coordinateAnchor a)
  have hnorm : ∑ i, Complex.normSq (v i) = 1 :=
    CarriedAnchorFrame.companion_normSq hδ (coordinateAnchor_normSq a)
  refine ⟨v, ?_, hnorm, ?_⟩
  · have h := CarriedAnchorFrame.companion_orthogonal δ (coordinateAnchor a)
    simpa [coordinateAnchor, Pi.single_apply] using h
  · intro hzero
    simp [hzero] at hnorm

/-- A symmetry of the complete proposed input moves any nonzero transverse
response in every complex dimension greater than two. -/
-- Review role: BRIDGE | SymmetricCandidateStates.higher_dimension_packet_obstruction
theorem higher_dimension_packet_obstruction (compact : Bool) {n : ℕ}
    (hn : 2 < n) (Index : Type*) (δ : ℂ) (a : Fin n) (c : Index → ℂ)
    (v : Vec n) (horth : v a = 0) (hne : v ≠ 0) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 ∧ U.det = 1 ∧
      U.mulVec (coordinateAnchor a) = coordinateAnchor a ∧
      transport U (testPacket compact n Index δ a c) = testPacket compact n Index δ a c ∧
      U.mulVec v ≠ v := by
  obtain ⟨U, hU, hdet, hfix, hmove⟩ :=
    exists_det_one_unitary_fixing_coordinate_moving_vector hn a v horth hne
  exact ⟨U, hU, hdet, hfix,
    testPacket_stabilizer_fixed compact Index δ a c U hU hdet hfix, hmove⟩

/-- Explicit CH3/CP3 instance of the constructed double-flip obstruction. -/
-- Review role: BRIDGE | SymmetricCandidateStates.dimension_three_packet_obstruction
theorem dimension_three_packet_obstruction (compact : Bool) (Index : Type*)
    (δ : ℂ) (a : Fin 3) (c : Index → ℂ) (v : Vec 3)
    (horth : v a = 0) (hne : v ≠ 0) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℂ,
      U.conjTranspose * U = 1 ∧ U.det = 1 ∧
      U.mulVec (coordinateAnchor a) = coordinateAnchor a ∧
      transport U (testPacket compact 3 Index δ a c) = testPacket compact 3 Index δ a c ∧
      U.mulVec v ≠ v :=
  higher_dimension_packet_obstruction compact (by omega) Index δ a c v horth hne

/-- Explicit CH4/CP4 instance; both complementary sign flips remain genuine
symmetries of the entire retained test packet. -/
-- Review role: BRIDGE | SymmetricCandidateStates.dimension_four_packet_obstruction
theorem dimension_four_packet_obstruction (compact : Bool) (Index : Type*)
    (δ : ℂ) (a : Fin 4) (c : Index → ℂ) (v : Vec 4)
    (horth : v a = 0) (hne : v ≠ 0) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      U.conjTranspose * U = 1 ∧ U.det = 1 ∧
      U.mulVec (coordinateAnchor a) = coordinateAnchor a ∧
      transport U (testPacket compact 4 Index δ a c) = testPacket compact 4 Index δ a c ∧
      U.mulVec v ≠ v :=
  higher_dimension_packet_obstruction compact (by omega) Index δ a c v horth hne

/-- Only the stabilizer of this one input must fix its nonzero transverse
response. No response function away from the anchor is required. -/
-- Review role: ALTERNATIVE | SymmetricCandidateStates.dimension_two_of_stabilizer_fixed_response
theorem dimension_two_of_stabilizer_fixed_response {n : ℕ}
    (a : Fin n) (v : Vec n) (horth : v a = 0) (hne : v ≠ 0)
    (hfixed : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a → U.mulVec v = v) : n = 2 := by
  have hle : n ≤ 2 := by
    by_contra! hn
    obtain ⟨U, hU, hdet, hfix, hmove⟩ :=
      exists_det_one_unitary_fixing_coordinate_moving_vector hn a v horth hne
    exact hmove (hfixed U hU hdet hfix)
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    exact Fin.elim0 a
  have hn1 : n ≠ 1 := by
    intro h
    subst n
    exact hne (dimension_one_transverse_zero a v horth)
  omega

/-- Transport both components of a proposed closure output. -/
-- Review role: SUPPORT | SymmetricCandidateStates.outputTransport
def outputTransport {n : ℕ} {Index : Type*} (U : Matrix (Fin n) (Fin n) ℂ)
    (output : Kernel n × Packet n Index) : Kernel n × Packet n Index :=
  (fun z w => output.1 (U.conjTranspose.mulVec z) (U.conjTranspose.mulVec w),
    transport U output.2)

/-- Connect one actual output to selection. Covariance of this SAME action on
the explicitly fixed packet, and its response readout, remain calculations
to supply. No admission or universal symmetry of arbitrary states is inferred. -/
-- Review role: ALTERNATIVE | SymmetricCandidateStates.dimension_two_of_actual_packet_output
theorem dimension_two_of_actual_packet_output (compact : Bool) {n : ℕ}
    (Index : Type*) (δ : ℂ) (a : Fin n) (c : Index → ℂ)
    (P : Drk.DRK.ClosureProposal (Kernel n) (Packet n Index))
    (output : Kernel n × Packet n Index)
    (hout : P.action (testPacket compact n Index δ a c) = some output)
    (hcov : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      P.action (transport U (testPacket compact n Index δ a c)) =
        some (outputTransport U output))
    (readout : Kernel n × Packet n Index → Vec n)
    (hreadout : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      readout (outputTransport U output) = U.mulVec (readout output))
    (horth : readout output a = 0) (hne : readout output ≠ 0) : n = 2 := by
  apply dimension_two_of_stabilizer_fixed_response a (readout output) horth hne
  intro U hU hdet hfix
  have h := hcov U hU hdet hfix
  rw [testPacket_stabilizer_fixed compact Index δ a c U hU hdet hfix, hout] at h
  have heq : output = outputTransport U output := Option.some.inj h
  rw [← hreadout U hU hdet hfix, ← heq]

end Drk.FPL.SymmetricCandidateStates
