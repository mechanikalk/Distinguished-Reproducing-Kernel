import Drk.Papers.NoFreeParameters.ActualPresentationOperator
import Drk.Papers.NoFreeParameters.RecursivePhaseReconstruction
import Drk.Papers.NoFreeParameters.ProducedSectionFrameSelection
import Drk.Papers.NoFreeParameters.KernelReturnRigidity

/-!
Nondegeneracy calculated from consecutive produced sections.

For the implemented CH2 / CP2 successor, decode the entering and produced
marker sections by their spatial first jets. Their signed two-column frame
has Gram matrix I at every event. Determinant multiplicativity then proves
nondegeneracy without using a determinant-equals-phase reconstruction theorem.
Any proposal realizing THESE generated presentations inherits the result on
its own recursive history. The marker coefficient only decodes its label;
neither the maintained kernel nor a produced section is rescaled.

In unspecified dimension, exact common-matrix kernel return preserves the
spatial Gram matrix and preserves nondegeneracy of an already selected frame.
It does not generate a nondegenerate frame from an axial family. The last
selection lemma needs only one actual noncollinear vector fixed by the
anchor stabilizer, rather than a whole invertible ordered frame. Its fixedness
and noncollinearity remain construction obligations for a generic return.

The concrete calculation still uses the existing dimension-two constructor.
No new datum field, phase-reconstruction axiom, continuity in phase, or
unconditional dimension-selection claim is introduced here.
-/

noncomputable section
namespace Drk.FPL.ProducedFrameNondegeneracy

section Actual
open Filter Topology Matrix
open GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ProducedPhaseReconstruction RecursivePhaseReconstruction
open ActualPresentationOperator GeneratedSectionPresentations

/-- No phase determinant formula is used: positive Gram return gives rank. -/
-- Review role: SUPPORT | ProducedFrameNondegeneracy.det_ne_zero_of_gram
theorem det_ne_zero_of_gram {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (hB : B.conjTranspose * B = 1) : B.det ≠ 0 := by
  have hd := congrArg Matrix.det hB
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro hz
  rw [hz, mul_zero] at hd
  exact zero_ne_one hd

/-- Both signed kernels use the same calculation, on the same actual successor. -/
-- Review role: BRIDGE | ProducedFrameNondegeneracy.actual_decoded_frame_gram
theorem actual_decoded_frame_gram (compact : Bool) (Index : Type*)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (i : Index)
    {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction)) :
    let B := decodedFrame s.direction r
      (((gluedProposal compact Index).successor s).content i : Section)
    B.conjTranspose * B = 1 := by
  dsimp only
  rw [actual_decoded_frame compact Index hs i hr hsection]
  exact CarriedAnchorFrame.frame_unitary hs.2.1 hs.2.2

/-- The entering direction can also be read from the entering section. The
readout therefore uses consecutive section contents, not a stored phase tag. -/
-- Review role: BRIDGE | ProducedFrameNondegeneracy.consecutive_section_frame_gram
theorem consecutive_section_frame_gram (compact : Bool) (Index : Type*)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (i : Index)
    {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction)) :
    let B := decodedFrame (directionFromSection r (s.content i : Section)) r
      (((gluedProposal compact Index).successor s).content i : Section)
    B.conjTranspose * B = 1 ∧ B.det ≠ 0 := by
  have hi : directionFromSection r (s.content i : Section) = s.direction := by
    rw [hsection]
    exact directionFromSection_kernelSection compact _ hr
  dsimp only
  rw [hi]
  have hB := actual_decoded_frame_gram compact Index hs i hr hsection
  exact ⟨hB, det_ne_zero_of_gram _ hB⟩

/-- Both columns are decoded from consecutive section events at EVERY step.
Admission and the marker relation are propagated by the existing full update. -/
-- Review role: BRIDGE | ProducedFrameNondegeneracy.recursive_consecutive_section_frame_gram
theorem recursive_consecutive_section_frame_gram (compact : Bool) (Index : Type*)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (i : Index)
    {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction))
    (m : ℕ) :
    let B := decodedFrame
      (directionFromSection r ((((gluedProposal compact Index).successor^[m]) s).content i : Section))
      r ((((gluedProposal compact Index).successor^[m + 1]) s).content i : Section)
    B.conjTranspose * B = 1 ∧ B.det ≠ 0 := by
  have hm : GluedAdmitted compact Index (((gluedProposal compact Index).successor^[m]) s) :=
    DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs m
  simpa only [Function.iterate_succ_apply'] using
    consecutive_section_frame_gram compact Index hm i hr
      (marker_at_each_event compact Index i r hsection m)

/-- A candidate realizing these actual presentations inherits the same
nondegenerate consecutive-section readout throughout its own history. This
uses no assumed operator on its output and no determinant/phase equality. -/
-- Review role: BRIDGE | ProducedFrameNondegeneracy.same_presentations_recursive_gram
theorem same_presentations_recursive_gram (compact : Bool) (Index : Type*)
    [TopologicalSpace (Kernel × State compact Index)]
    [T2Space (Kernel × State compact Index)]
    (P : DRK.ClosureProposal Kernel (State compact Index))
    (hreal : DRK.Analytic.Realizes (presentations compact Index) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (i : Index)
    {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction))
    (m : ℕ) :
    let B := decodedFrame
      (directionFromSection r (((P.successor^[m]) s).content i : Section))
      r (((P.successor^[m + 1]) s).content i : Section)
    B.conjTranspose * B = 1 ∧ B.det ≠ 0 := by
  have hsucc : P.successor = (gluedProposal compact Index).successor :=
    funext (successor_of_generated_limits P hreal)
  rw [hsucc]
  exact recursive_consecutive_section_frame_gram compact Index hs i hr hsection m

open CarriedAnchorFrame

/-- Raw section labels retain the marker radius: no division by r occurs. -/
-- Review role: BRIDGE | ProducedFrameNondegeneracy.actual_raw_consecutive_frame_gram
theorem actual_raw_consecutive_frame_gram (compact : Bool) (Index : Type*)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (i : Index)
    {r : ℂ} (hr : r ≠ 0)
    (hsection : (s.content i : Section) = kernelSection compact 3 (r • s.direction)) :
    let C := columns (labelFromSection (s.content i : Section))
      (labelFromSection (((gluedProposal compact Index).successor s).content i : Section))
    C.conjTranspose * C = (Complex.normSq r : ℂ) • 1 ∧ C.det ≠ 0 := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  have hD : D.conjTranspose * D = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [D, Matrix.mul_apply, Fin.sum_univ_two]
  have hB : (frame s.phase s.direction * D).conjTranspose *
      (frame s.phase s.direction * D) = 1 := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = D.conjTranspose * ((frame s.phase s.direction).conjTranspose *
          frame s.phase s.direction) * D := by noncomm_ring
      _ = 1 := by rw [frame_unitary hs.2.1 hs.2.2, Matrix.mul_one, hD]
  have hC : columns (labelFromSection (s.content i : Section))
      (labelFromSection (((gluedProposal compact Index).successor s).content i : Section)) =
      r • (frame s.phase s.direction * D) := by
    rw [actual_marker_section compact Index i r hsection, hsection,
      labelFromSection_kernelSection, labelFromSection_kernelSection]
    have hdir : ((gluedProposal compact Index).successor s).direction =
        -companion s.phase s.direction := own_direction hs.2.2
    rw [hdir]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [columns, frame, D]
  dsimp only
  rw [hC]
  have hgram : (r • (frame s.phase s.direction * D)).conjTranspose *
      (r • (frame s.phase s.direction * D)) = (Complex.normSq r : ℂ) • 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hB, Complex.normSq_eq_conj_mul_self]
    rfl
  refine ⟨hgram, ?_⟩
  have hd := congrArg Matrix.det hgram
  rw [Matrix.det_mul] at hd
  intro hz
  rw [hz, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hd
  have hp : (Complex.normSq r : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr hr).ne'
  exact (pow_ne_zero _ hp) hd.symm


end Actual

section General
open Matrix SectionFrameReconstruction KernelJetCarrier

/-- Exact same-kernel return preserves the spatial decoded Gram matrix.
This is a geometric-label statement, not an RKHS Gram statement. -/
-- Review role: BRIDGE | ProducedFrameNondegeneracy.decoded_gram_preserved
theorem decoded_gram_preserved {n : ℕ} (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (R : Matrix (Fin n) (Fin n) ℂ)
    (hreturn : ∀ z w, kernel compact p (R.mulVec z) (R.mulVec w) = kernel compact p z w)
    (f : Fin n → SectionFrameReconstruction.Section n) (w : Fin n → Vec n)
    (hsections : ∀ j, f j = kernelSection compact p (w j)) :
    let B := frameFromSections p f
    let C := frameFromSections p (fun j => KernelSectionTransport.pullback R (f j))
    C.conjTranspose * C = B.conjTranspose * B := by
  dsimp only
  rw [frameFromSections_covariant compact p hp R f w hsections]
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc R.conjTranspose R,
    KernelReturnRigidity.unitary_of_kernel_return compact p hp R hreturn, Matrix.one_mul]

/-- The same transport preserves exactly whether the decoded frame is
nondegenerate. It does not manufacture rank from a degenerate input frame. -/
-- Review role: BRIDGE | ProducedFrameNondegeneracy.decoded_nondegenerate_iff
theorem decoded_nondegenerate_iff {n : ℕ} (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (R : Matrix (Fin n) (Fin n) ℂ) (hR : R.conjTranspose * R = 1)
    (f : Fin n → SectionFrameReconstruction.Section n) (w : Fin n → Vec n)
    (hsections : ∀ j, f j = kernelSection compact p (w j)) :
    (frameFromSections p (fun j => KernelSectionTransport.pullback R (f j))).det ≠ 0 ↔
      (frameFromSections p f).det ≠ 0 := by
  have hdetR : R.det ≠ 0 := by
    have h := congrArg Matrix.det hR
    rw [Matrix.det_mul, Matrix.det_one] at h
    intro hz
    simp [hz] at h
  rw [frame_determinant_covariant compact p hp R f w hsections]
  exact mul_ne_zero_iff.trans (and_iff_right hdetR)

/-- A single actual noncollinear vector is sufficient for the stabilizer trap;
there is no need for an n-column reconstructed frame. -/
-- Review role: ALTERNATIVE | ProducedFrameNondegeneracy.dimension_eq_two_of_fixed_noncollinear_vector
theorem dimension_eq_two_of_fixed_noncollinear_vector {n : ℕ}
    (a : Fin n) (v : Fin n → ℂ)
    (hfixed : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec ((Pi.single a (1 : ℂ) : Fin n → ℂ)) = (Pi.single a (1 : ℂ) : Fin n → ℂ) → U.mulVec v = v)
    (hnoncollinear : ¬ ∃ c : ℂ, v = c • (Pi.single a (1 : ℂ) : Fin n → ℂ)) : n = 2 := by
  classical
  let w : Fin n → ℂ := v - v a • (Pi.single a (1 : ℂ) : Fin n → ℂ)
  have hwa : w a = 0 := by simp [w]
  have hw : w ≠ 0 := by
    intro hwzero
    apply hnoncollinear
    exact ⟨v a, sub_eq_zero.mp hwzero⟩
  have hle : n ≤ 2 := by
    by_contra! hn
    obtain ⟨U, hU, hdet, hfix, hmove⟩ :=
      IntrinsicCompanionSelection.exists_det_one_unitary_fixing_coordinate_moving_vector
        hn a w hwa hw
    apply hmove
    dsimp only [w]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hfixed U hU hdet hfix, hfix]
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    exact Fin.elim0 a
  have hn1 : n ≠ 1 := by
    intro h
    subst n
    apply hw
    funext j
    have hj : j = a := Subsingleton.elim _ _
    simpa only [hj] using hwa
  omega


end General

end Drk.FPL.ProducedFrameNondegeneracy
