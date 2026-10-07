import Drk.Papers.NoFreeParameters.SectionFrameReconstruction
import Drk.Papers.NoFreeParameters.IntrinsicCompanionSelection
import Drk.Papers.NoFreeParameters.SymmetricCandidateStates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
A conditional dimension bound from actual consecutive sections and allowed
presentation symmetry on the complete original one-anchor packet.

The actual ordered-frame readout is calculated from selected retained source
and next-output sections. Its covariance follows from section pullback and
fixedness of the source axis sections, so the final endpoint has no separately
supplied frame-covariance premise. All other indexed content remains in the
same source and output states.

One must still calculate coherence and nondegeneracy of that selected family
in the SAME actual output, and transport of already allowed presentations.
Equality of their complete limits is proved before applying the frame readout;
there is no derivative/limit interchange or frame-readout continuity premise.
The conclusion is n <= 2. These are conditional construction bridges, not a
claim of generic test-packet admission, a universal DRK action, or n = 2
without a lower bound.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ProducedSectionFrameSelection

open Matrix Filter Topology Drk.DRK
open IntrinsicCompanionSelection SymmetricCandidateStates SectionFrameReconstruction

/-- Fixing every ordered column of a nondegenerate frame forces the matrix
itself to be the identity. A fixed determinant alone would not suffice. -/
-- Review role: SUPPORT | ProducedSectionFrameSelection.matrix_eq_one_of_fixed_nondegenerate_frame
theorem matrix_eq_one_of_fixed_nondegenerate_frame {n : ℕ}
    (B U : Matrix (Fin n) (Fin n) ℂ) (hB : B.det ≠ 0)
    (hfix : U * B = B) : U = 1 := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hcancel := congrArg (fun M => M * B⁻¹) hfix
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hunit, Matrix.mul_one]
    using hcancel

/-- Above dimension two the determinant-one stabilizer of ONE coordinate
anchor is nontrivial, so it cannot fix a nondegenerate ordered frame. -/
-- Review role: ALTERNATIVE | ProducedSectionFrameSelection.dimension_le_two_of_fixed_nondegenerate_frame
theorem dimension_le_two_of_fixed_nondegenerate_frame {n : ℕ} (a : Fin n)
    (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.det ≠ 0)
    (hframecov : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (Pi.single a (1 : ℂ)) = Pi.single a (1 : ℂ) → U * B = B) :
    n ≤ 2 := by
  classical
  by_contra! hn
  obtain ⟨j, hja, _⟩ := Fin.exists_ne_and_ne_of_two_lt a a hn
  let v : Fin n → ℂ := Pi.single j 1
  have hva : v a = 0 := by simp [v, Ne.symm hja]
  have hv : v ≠ 0 := by
    intro hzero
    have h := congrFun hzero j
    simp [v] at h
  obtain ⟨U, hU, hdet, hfix, hmove⟩ :=
    exists_det_one_unitary_fixing_coordinate_moving_vector hn a v hva hv
  have hidentity := matrix_eq_one_of_fixed_nondegenerate_frame B U hB
    (hframecov U hU hdet hfix)
  apply hmove
  rw [hidentity, Matrix.one_mulVec]

/-- The frame readout is applied AFTER equality of actual whole outputs has
been proved. Its continuity is therefore unnecessary. -/
-- Review role: BRIDGE | ProducedSectionFrameSelection.actual_frame_fixed_of_allowed_presentation_symmetry
theorem actual_frame_fixed_of_allowed_presentation_symmetry
    {K S I : Type*} [Zero K] [TopologicalSpace (K × S)] [T2Space (K × S)]
    {n : ℕ} (A : Analytic.Presentations S (K × S) I)
    (l : Filter I) [NeBot l] (P : ClosureProposal K S)
    (hreal : Analytic.Realizes A l P) {s : S} {output : K × S}
    (hout : P.action s = some output)
    (g : (K × S) → (K × S)) (hg : Continuous g)
    (p q : A.presentation s)
    (hcalc : ∀ᶠ i in l, A.value s p i = g (A.value s q i))
    (R : (K × S) → Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ)
    (hreadout : R (g output) = U * R output) : U * R output = R output := by
  have hfixed := output_fixed_of_allowed_presentation_symmetry
    A l P hreal hout g hg p q hcalc
  exact hreadout.symm.trans (congrArg R hfixed)

/-- A calculated symmetry of allowed presentations of the original complete
packet fixes the ACTUAL reconstructed frame and yields the dimension bound.
The transported presentation is not declared allowed by this conclusion:
its type in hcalc requires it to belong to the supplied presentation family. -/
-- Review role: ALTERNATIVE | ProducedSectionFrameSelection.dimension_le_two_of_testPacket_presentations
theorem dimension_le_two_of_testPacket_presentations
    (compact : Bool) {n : ℕ} (Index I : Type*)
    [TopologicalSpace (Kernel n × Packet n Index)]
    [T2Space (Kernel n × Packet n Index)]
    (δ : ℂ) (a : Fin n) (c : Index → ℂ)
    (A : Analytic.Presentations (Packet n Index) (Kernel n × Packet n Index) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal (Kernel n) (Packet n Index))
    (hreal : Analytic.Realizes A l P) (output : Kernel n × Packet n Index)
    (hout : P.action (testPacket compact n Index δ a c) = some output)
    (hcontinuous : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      Continuous (outputTransport (Index := Index) U))
    (hcalc : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      ∃ p : A.presentation (transport U (testPacket compact n Index δ a c)),
      ∃ q : A.presentation (testPacket compact n Index δ a c),
        ∀ᶠ j in l,
          A.value (transport U (testPacket compact n Index δ a c)) p j =
            outputTransport U (A.value (testPacket compact n Index δ a c) q j))
    (R : (Kernel n × Packet n Index) → Matrix (Fin n) (Fin n) ℂ)
    (hreadout : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      R (outputTransport U output) = U * R output)
    (hdet : (R output).det ≠ 0) : n ≤ 2 := by
  apply dimension_le_two_of_fixed_nondegenerate_frame a (R output) hdet
  intro U hU hUdet hfix
  have hinput := testPacket_stabilizer_fixed compact Index δ a c U hU hUdet hfix
  have hpresentations := hcalc U hU hUdet hfix
  rw [hinput] at hpresentations
  obtain ⟨p, q, hpq⟩ := hpresentations
  exact actual_frame_fixed_of_allowed_presentation_symmetry
    A l P hreal hout (outputTransport U) (hcontinuous U hU hUdet hfix) p q hpq
    R U (hreadout U hU hUdet hfix)

/-- Select columns from the SAME original packet and its NEXT actual output.
This is a readout of retained content, not a replacement of either whole state.
It permits the source-marker / produced-marker frame used by the C2 example;
output axis labels alone need not span a frame. Frame covariance is calculated
from section transport and fixedness of source axis sections, not supplied as
an hreadout premise. Coherence and nondegeneracy of this selected family and
allowed-presentation transport remain explicit construction obligations. -/
-- Review role: ALTERNATIVE | ProducedSectionFrameSelection.dimension_le_two_of_consecutive_sections
theorem dimension_le_two_of_consecutive_sections
    (compact : Bool) {n : ℕ} (Index I : Type*)
    [TopologicalSpace (Drk.FPL.SymmetricCandidateStates.Kernel n × Packet n Index)]
    [T2Space (Drk.FPL.SymmetricCandidateStates.Kernel n × Packet n Index)]
    (δ : ℂ) (a : Fin n) (c : Index → ℂ)
    (A : Analytic.Presentations (Packet n Index)
      (Drk.FPL.SymmetricCandidateStates.Kernel n × Packet n Index) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal (Drk.FPL.SymmetricCandidateStates.Kernel n) (Packet n Index))
    (hreal : Analytic.Realizes A l P)
    (output : Drk.FPL.SymmetricCandidateStates.Kernel n × Packet n Index)
    (hout : P.action (testPacket compact n Index δ a c) = some output)
    (hcontinuous : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      Continuous (outputTransport (Index := Index) U))
    (hcalc : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      ∃ p : A.presentation (transport U (testPacket compact n Index δ a c)),
      ∃ q : A.presentation (testPacket compact n Index δ a c),
        ∀ᶠ j in l,
          A.value (transport U (testPacket compact n Index δ a c)) p j =
            outputTransport U (A.value (testPacket compact n Index δ a c) q j))
    (slots : Fin n → Index) (useSource : Fin n → Bool) (w : Fin n → (Fin n → ℂ))
    (hsections : ∀ j,
      (if useSource j then (testPacket compact n Index δ a c).content (slots j)
        else output.2.content (slots j)) =
      Drk.FPL.KernelJetCarrier.kernelSection compact (n + 1) (w j))
    (hdet : Matrix.det (fun (row col : Fin n) => w col row) ≠ 0) :
    n ≤ 2 := by
  let chosen (y : Drk.FPL.SymmetricCandidateStates.Kernel n × Packet n Index)
      (j : Fin n) : SectionFrameReconstruction.Section n :=
    if useSource j then (testPacket compact n Index δ a c).content (slots j)
      else y.2.content (slots j)
  apply dimension_le_two_of_testPacket_presentations compact Index I δ a c
    A l P hreal output hout hcontinuous hcalc
    (fun y => frameFromSections (n + 1) (chosen y))
  · intro U _ _ hfix
    have hchosen : chosen (outputTransport U output) =
        fun j => Drk.FPL.KernelSectionTransport.pullback U (chosen output j) := by
      funext j
      dsimp only [chosen]
      cases useSource j with
      | false => rfl
      | true =>
          exact (axis_section_fixed compact (n + 1) U (coordinateAnchor a) hfix
            (c (slots j))).symm
    rw [hchosen]
    exact frameFromSections_covariant compact (n + 1) (by omega) U
      (chosen output) w hsections
  · rw [frameFromSections_labels compact (n + 1) (by omega) _ w hsections]
    exact hdet

end Drk.FPL.ProducedSectionFrameSelection

-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
