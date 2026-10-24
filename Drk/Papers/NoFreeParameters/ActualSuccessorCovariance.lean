import Drk.Papers.NoFreeParameters.IntrinsicPhaseSuccessor
import Drk.Papers.NoFreeParameters.IntrinsicGeneratorRecursion

/-!
Paper extract: calculate unitary covariance of the companion, the carried
return, every transported input field, and the actual successor. Shared state equality and norm-preservation lemmas are reused. Separate recursive phase-witness and
phase-seed specializations are omitted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualSuccessorCovariance

open Matrix GlobalReturnSuccessor IntrinsicPhaseSuccessor CarriedAnchorFrame
open KernelJetCarrier KernelSectionTransport CommutatorSelection IntrinsicGeneratorRecursion

/-- The transported determinant and anchor regenerate the transported companion. -/
-- Review role: BRIDGE | ActualSuccessorCovariance.companion_unitary_covariance
theorem companion_unitary_covariance (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (δ : ℂ) (u : Vec)
    (hu : ∑ i, Complex.normSq (u i) = 1) :
    companion (U.det * δ) (U.mulVec u) = U.mulVec (companion δ u) := by
  have hnorm : ∑ i, Complex.normSq ((U.mulVec u) i) = 1 := by
    rw [unitary_normSq U hU, hu]
  have horth : ∑ i, star ((U.mulVec u) i) * (U.mulVec (companion δ u)) i = 0 := by
    have hov : overlap (U.mulVec (companion δ u)) (U.mulVec u) =
        overlap (companion δ u) u := by
      simpa only [conjTranspose_conjTranspose, mulVec_mulVec, hU, one_mulVec] using
        overlap_adjoint U.conjTranspose (companion δ u) (U.mulVec u)
    have hz : overlap (companion δ u) u = 0 := by
      simpa [overlap, mul_comm] using companion_orthogonal δ u
    simpa [overlap, mul_comm] using hov.trans hz
  have hframe : (!![(U.mulVec u) 0, (U.mulVec (companion δ u)) 0;
      (U.mulVec u) 1, (U.mulVec (companion δ u)) 1]) = U * frame δ u := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frame, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdet : (!![(U.mulVec u) 0, (U.mulVec (companion δ u)) 0;
      (U.mulVec u) 1, (U.mulVec (companion δ u)) 1]).det = U.det * δ := by
    rw [hframe, Matrix.det_mul, frame_det δ hu]
  exact (companion_unique (U.det * δ) hnorm horth hdet).symm

/-- The same carried construction gives the conjugated return without a matrix-form input. -/
-- Review role: BRIDGE | ActualSuccessorCovariance.sharedReturn_covariance
theorem sharedReturn_covariance (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (δ : ℂ) (u : Vec)
    (hu : ∑ i, Complex.normSq (u i) = 1) :
    sharedReturn (U.det * δ) (U.mulVec u) =
      U * sharedReturn δ u * U.conjTranspose := by
  change tangentGenerator (U.mulVec u) (companion (U.det * δ) (U.mulVec u)) = _
  rw [companion_unitary_covariance U hU δ u hu, tangentGenerator_covariance U hU]
  rfl

/-- Transport every field of the same whole state with one geometric symmetry. -/
-- Review role: SUPPORT | ActualSuccessorCovariance.transportState
def transportState (compact : Bool) (Index : Type*)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (s : State compact Index) : State compact Index where
  kernelIn := fun z w => s.kernelIn (U.conjTranspose.mulVec z) (U.conjTranspose.mulVec w)
  phase := U.det * s.phase
  direction := U.mulVec s.direction
  content := fun i => sectionTransport compact U (s.content i)

private theorem sectionTransport_comp (compact : Bool)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (f : sectionSpan compact) :
    sectionTransport compact A (sectionTransport compact B f) =
      sectionTransport compact (A * B) f := by
  apply Subtype.ext
  funext z
  change (f : Section) (B.conjTranspose.mulVec (A.conjTranspose.mulVec z)) =
    (f : Section) ((A * B).conjTranspose.mulVec z)
  rw [conjTranspose_mul, mulVec_mulVec]

/-- All fields of the actual state-generated successor obey the same covariance. -/
-- Review role: BRIDGE | ActualSuccessorCovariance.glued_successor_covariance
theorem glued_successor_covariance (compact : Bool) (Index : Type*)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    (gluedProposal compact Index).successor (transportState compact Index U s) =
      transportState compact Index U ((gluedProposal compact Index).successor s) := by
  let Q := sharedReturn s.phase s.direction
  let Q' := sharedReturn (U.det * s.phase) (U.mulVec s.direction)
  have hq : Q' = U * Q * U.conjTranspose :=
    sharedReturn_covariance U hU s.phase s.direction hs.2.2
  have hleft : U.conjTranspose * Q' = Q * U.conjTranspose := by
    rw [hq]
    calc
      _ = (U.conjTranspose * U) * Q * U.conjTranspose := by noncomm_ring
      _ = Q * U.conjTranspose := by rw [hU, one_mul]
  have hright : Q' * U = U * Q := by
    rw [hq]
    calc
      _ = U * Q * (U.conjTranspose * U) := by noncomm_ring
      _ = U * Q := by rw [hU, mul_one]
  apply state_ext
  · funext z w
    change s.kernelIn (U.conjTranspose.mulVec (Q'.mulVec z))
      (U.conjTranspose.mulVec (Q'.mulVec w)) =
        s.kernelIn (Q.mulVec (U.conjTranspose.mulVec z))
          (Q.mulVec (U.conjTranspose.mulVec w))
    simp only [mulVec_mulVec, hleft]
  · rfl
  · change Q'.mulVec (U.mulVec s.direction) = U.mulVec (Q.mulVec s.direction)
    simp only [mulVec_mulVec, hright]
  · funext i
    change sectionTransport compact Q' (sectionTransport compact U (s.content i)) =
      sectionTransport compact U (sectionTransport compact Q (s.content i))
    rw [sectionTransport_comp, sectionTransport_comp, hright]

end Drk.FPL.ActualSuccessorCovariance
