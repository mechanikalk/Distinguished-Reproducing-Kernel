import Drk.Papers.NoFreeParameters.ActualSuccessorJets
import Drk.Papers.NoFreeParameters.KernelMixedResponse
import Mathlib.Tactic.NoncommRing

/-!
Calculate the block residual Z of the existing shared successor from its
actual produced-section responses. The projector is onto the carried unit
direction in the C2 tangent carrier. Orthogonality of its derived companion
annihilates both diagonal blocks; faithful first jets identify the same Q
in the actual section response. The same full-carrier return has signed
determinant character one, and renewed admission supplies Z = 0 at every
successor without a new response, phase, or regeneration premise.

This is a calculation for GlobalReturnSuccessor, which already constructs
the CH2 realization. It does not identify every full-datum realization with
that construction. It concerns the same one-step Q relative to each renewed
direction, not the diagonal blocks of the composite Q^k. The projector onto
the homogeneous distinguished line is a different projector. A finite line
multiplier of one must not be confused with an infinitesimal line generator
of one.
-/

noncomputable section
namespace Drk.FPL.ProducedSectionResidual

open Matrix KernelJetCarrier KernelMixedResponse CommutatorSelection
open CarriedAnchorFrame GlobalReturnSuccessor

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ

local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The two blocks of the same matrix that projector motion does not recover. -/
-- Review role: SUPPORT | ProducedSectionResidual.diagonalResidual
def diagonalResidual (P B : Matrix n n ℂ) : Matrix n n ℂ :=
  P * B * P + (1 - P) * B * (1 - P)

/-- Recovering a matrix from its projector commutator leaves exactly Z. This
identity does not assert that an arbitrary actual response has Z = 0. -/
-- Review role: SUPPORT | ProducedSectionResidual.commutator_remainder
theorem commutator_remainder (P B : Matrix n n ℂ) (hP : P * P = P) :
    (B * P - P * B) * P - P * (B * P - P * B) =
      B - diagonalResidual P B := by
  unfold diagonalResidual
  calc
    (B * P - P * B) * P - P * (B * P - P * B) =
        B * (P * P) + (P * P) * B - P * B * P - P * B * P := by
          noncomm_ring
    _ = B - (P * B * P + (1 - P) * B * (1 - P)) := by
      rw [hP]
      noncomm_ring

omit [DecidableEq n] in
private theorem dyad_product (u v x y : n → ℂ) :
    dyad u v * dyad x y = overlap x v • dyad u y := by
  ext i j
  simp only [Matrix.mul_apply, dyad, Matrix.smul_apply, smul_eq_mul, overlap]
  calc
    ∑ k, u i * star (v k) * (x k * star (y j)) =
        ∑ k, (x k * star (v k)) * (u i * star (y j)) := by
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = _ := (Finset.sum_mul ..).symm

omit [Fintype n] [DecidableEq n] in
private theorem pair_eq_dyads (u v : n → ℂ) :
    pairBlock u v = dyad u v - dyad v u := rfl

/-- A calculated orthogonal pair has zero blocks on the anchor line and its
complement. The actual companion supplies these hypotheses below. -/
-- Review role: SUPPORT | ProducedSectionResidual.orthogonal_pair_residual_zero
theorem orthogonal_pair_residual_zero (u v : n → ℂ)
    (hu : overlap u u = 1) (huv : overlap u v = 0) (hvu : overlap v u = 0) :
    diagonalResidual (dyad u u) (pairBlock u v) = 0 := by
  have hleft : dyad u u * pairBlock u v = dyad u v := by
    simp [pair_eq_dyads, mul_sub, dyad_product, hu, hvu]
  have hright : pairBlock u v * dyad u u = -dyad v u := by
    simp [pair_eq_dyads, sub_mul, dyad_product, hu, huv]
  have hblock : dyad u u * pairBlock u v * dyad u u = 0 := by
    rw [hleft, dyad_product, huv, zero_smul]
  unfold diagonalResidual
  rw [hblock, zero_add]
  calc
    (1 - dyad u u) * pairBlock u v * (1 - dyad u u) =
        pairBlock u v - dyad u u * pairBlock u v -
          pairBlock u v * dyad u u + dyad u u * pairBlock u v * dyad u u := by
            noncomm_ring
    _ = 0 := by rw [hblock, hleft, hright, pair_eq_dyads]; abel

/-- The actual derived companion supplies orthogonality and the vanishing
intrinsic trace correction; neither is an input to this calculation. -/
-- Review role: BRIDGE | ProducedSectionResidual.sharedReturn_residual_zero
theorem sharedReturn_residual_zero (δ : ℂ) (ν : Vec)
    (hν : ∑ i, Complex.normSq (ν i) = 1) :
    diagonalResidual (dyad ν ν) (sharedReturn δ ν) = 0 := by
  rw [sharedReturn, tangentGenerator_eq_pairBlock]
  have hu : overlap ν ν = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hν
    simpa [overlap, Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm] using h
  have hvu : overlap (companion δ ν) ν = 0 := by
    simpa [overlap, mul_comm] using companion_orthogonal δ ν
  have huv : overlap ν (companion δ ν) = 0 := by
    have h := congrArg star hvu
    simpa [overlap, mul_comm] using h
  exact orthogonal_pair_residual_zero ν (companion δ ν) hu huv hvu

/-- Any matrix representing these actual produced-section derivatives has
zero residual. The existing faithful-jet theorem identifies it with Q;
no commutator identity or vanishing residual is supplied. -/
-- Review role: BRIDGE | ProducedSectionResidual.actual_section_response_residual_zero
theorem actual_section_response_residual_zero
    (compact : Bool) (δ : ℂ) (ν : Vec)
    (hν : ∑ i, Complex.normSq (ν i) = 1)
    (R : Matrix (Fin 2) (Fin 2) ℂ)
    (hR : ∀ v z : Vec, HasDerivAt (fun t : ℝ =>
      (((proposal compact Unit δ ν).successor
        (ActualSuccessorJets.kernelSectionState compact δ ν (t • v))).content () : Section) z)
      (jet 3 (R.mulVec v) z) 0) :
    diagonalResidual (dyad ν ν) R = 0 := by
  rw [ActualSuccessorJets.successor_derivative_matrix_unique compact δ ν R hR]
  exact sharedReturn_residual_zero δ ν hν

/-- Admission connects each carried frame to the same shared operator. -/
-- Review role: BRIDGE | ProducedSectionResidual.admitted_residual_zero
theorem admitted_residual_zero (compact : Bool) (Index : Type*) (δ : ℂ) (ν : Vec)
    {s : State compact Index} (hs : Admitted compact Index δ ν s) :
    diagonalResidual (dyad s.direction s.direction) (sharedReturn δ ν) = 0 := by
  rw [← hs.2.2]
  exact sharedReturn_residual_zero s.phase s.direction hs.2.1.2

/-- Every actual successor has zero residual for the same one-step Q relative
to its renewed direction. This uses the existing reproductive branch. -/
-- Review role: BRIDGE | ProducedSectionResidual.recursive_residual_zero
theorem recursive_residual_zero (compact : Bool) (Index : Type*) (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    {s : State compact Index} (hs : Admitted compact Index δ ν s) (k : ℕ) :
    let next := ((proposal compact Index δ ν).successor^[k]) s
    diagonalResidual (dyad next.direction next.direction) (sharedReturn δ ν) = 0 := by
  have hadm := DRK.RecursiveResponse.orbit_admitted (proposal compact Index δ ν)
    (domain compact Index δ ν hδ hν) (branch compact Index δ ν hδ hν) hs k
  exact admitted_residual_zero compact Index δ ν hadm

/-- The same full-carrier return has character one on both signed tangent
determinant lines. Its line factor is the one used by the section successor. -/
-- Review role: BRIDGE | ProducedSectionResidual.actual_determinant_character_one
theorem actual_determinant_character_one (compact : Bool) (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1) :
    IntrinsicDeterminantLine.signedCharacter compact (sharedReturn δ ν) 1 = 1 := by
  simp [IntrinsicDeterminantLine.signedCharacter, IntrinsicDeterminantLine.character,
    IntrinsicDeterminantLine.tangent, sharedReturn_det_one δ ν hδ hν]

end Drk.FPL.ProducedSectionResidual
