import Particles.MatterConstantQuotient
import Particles.FourCycleBridge
import Particles.QuarterTurnEigenframe

/-! The actual constant-section quotient has nine retained coefficients. Its
four-cycle is descended from the calculated return and diagonalized explicitly;
removing the constant removes only one fixed-phase coordinate. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ReducedCycleSectors
open Particles.UnitaryTools Particles.MatterRepresentation
open Particles.MatterConstantQuotient Particles.ModeReconstruction
open Drk.FPL Drk.FPL.CompactCubicSections

abbrev Retained := {j : Fin 10 // j ≠ 0}
abbrev Coeff := Retained → ℂ

private def positiveDegree (j : Fin 10) : Fin 3 := ![0,0,1,2,0,1,2,1,2,2] j

private theorem positiveDegree_spec (j : Retained) :
    MatterDecomposition.degree j.val = (positiveDegree j.val).succ := by
  rcases j with ⟨j, hj⟩
  change MatterDecomposition.degree j = (positiveDegree j).succ
  fin_cases j <;> first | exact False.elim (hj rfl) | decide

private theorem nonzero_of_positive (d : Fin 3) (j : MatterDecomposition.BlockIndex d.succ) :
    j.val ≠ 0 := by
  intro h
  have hd := j.property
  rw [h] at hd
  change (0 : Fin 4) = d.succ at hd
  exact (Fin.succ_ne_zero d) hd.symm

/-- The three actual surviving degree blocks contain precisely these nine coordinates. -/
def positiveCoordinates : Positive ≃ₗ[ℂ] Coeff where
  toFun b j := b (positiveDegree j.val) ⟨j.val, positiveDegree_spec j⟩
  invFun c d j := c ⟨j.val, nonzero_of_positive d j⟩
  left_inv b := by
    funext d j
    rcases j with ⟨j, hj⟩
    have hn : j ≠ 0 := nonzero_of_positive d ⟨j, hj⟩
    have hd : positiveDegree j = d := Fin.succ_injective 3
      ((positiveDegree_spec ⟨j, hn⟩).symm.trans hj)
    subst d
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- This carrier is the established quotient, not an independent nine-dimensional model. -/
def quotientCoordinates : Reduced ≃ₗ[ℂ] Coeff :=
  MatterConstantQuotient.decomposition.trans positiveCoordinates

theorem quotientCoordinates_quotientMap (f : Matter) (j : Retained) :
    quotientCoordinates (quotientMap f) j = coordinates.symm f j.val := rfl

def BlockIndex (k : Fin 4) := {j : Retained // FourCycleSectors.phaseIndex j.val = k}
abbrev Block (k : Fin 4) := BlockIndex k → ℂ
instance (k : Fin 4) : Fintype (BlockIndex k) :=
  inferInstanceAs (Fintype {j : Retained // FourCycleSectors.phaseIndex j.val = k})

def split : Coeff ≃ₗ[ℂ] ((k : Fin 4) → Block k) where
  toFun c _ j := c j.val
  invFun b j := b (FourCycleSectors.phaseIndex j.val) ⟨j, rfl⟩
  left_inv _ := rfl
  right_inv b := by
    funext k j
    rcases j with ⟨j, hj⟩
    subst k
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def decomposition : Reduced ≃ₗ[ℂ] ((k : Fin 4) → Block k) :=
  quotientCoordinates.trans split

theorem dimensions : (fun k : Fin 4 => Module.finrank ℂ (Block k)) = ![1,3,2,3] := by
  funext k
  simp only [Block, Module.finrank_pi]
  fin_cases k <;> decide

theorem fixed_dimension : Module.finrank ℂ (Block 0) = 1 := congrFun dimensions 0

theorem nontrivial_dimensions :
    (Module.finrank ℂ (Block 1), Module.finrank ℂ (Block 2), Module.finrank ℂ (Block 3)) =
      (3,2,3) := by
  rw [congrFun dimensions 1, congrFun dimensions 2, congrFun dimensions 3]
  rfl

theorem nontrivial_not_uniform : IsEmpty (Block 1 ≃ₗ[ℂ] Block 2) := by
  refine ⟨fun e => ?_⟩
  have h := e.finrank_eq
  rw [congrFun dimensions 1, congrFun dimensions 2] at h
  change 3 = 2 at h
  omega

/-- Degree-by-phase multiplicities, with columns ordered 1,i,-1,-i. -/
def degreePhaseMultiplicity (d : Fin 3) (k : Fin 4) : ℕ :=
  Fintype.card {j : Retained // MatterDecomposition.degree j.val = d.succ ∧
    FourCycleSectors.phaseIndex j.val = k}

theorem degree_phase_multiplicities : degreePhaseMultiplicity =
    ![![0,1,0,1], ![1,0,2,0], ![0,2,0,2]] := by
  funext d k
  fin_cases d <;> fin_cases k <;> decide

abbrev Q := QuarterTurnEigenframe.Q

theorem quarter_transport (f : Matter) : transport Q f = FourCycleSectors.sectionReturn f := by
  apply Subtype.ext
  funext z
  rw [FourCycleBridge.sectionReturn_pullback]
  change (f : GlobalReturnSuccessor.Section) (Q.val.conjTranspose.mulVec z) =
    (f : GlobalReturnSuccessor.Section) (HilbertPolya.CompactReturnSpectrum.quarterInverse z)
  apply congrArg (fun v : FrameIndex → ℂ => (f : GlobalReturnSuccessor.Section) v)
  funext i
  fin_cases i <;> simp [Q, QuarterTurnEigenframe.Q,
    HilbertPolya.CompactReturnSpectrum.quarterInverse,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem canonical_decomposition_return (v : Reduced) (k : Fin 4) :
    decomposition (frameAction Q v) k = FourCycleSectors.phase k • decomposition v k := by
  obtain ⟨f, rfl⟩ := quotientMap_surjective v
  rw [quotientMap_frameAction, quarter_transport]
  funext j
  change coordinates.symm (FourCycleSectors.sectionReturn f) j.val.val =
    FourCycleSectors.phase k * coordinates.symm f j.val.val
  change coordinates.symm (coordinates
    (HilbertPolya.CompactReturnSpectrum.coefficientQuarter (coordinates.symm f))) j.val.val = _
  rw [LinearEquiv.symm_apply_apply]
  change HilbertPolya.CompactReturnSpectrum.quarterPhase j.val.val * coordinates.symm f j.val.val = _
  rw [FourCycleSectors.phase_calculation, j.property]

def frameEquiv (B : U FrameIndex) : Reduced ≃ₗ[ℂ] Reduced :=
  { frameAction B with
    invFun := frameAction B⁻¹
    left_inv := fun v => by
      change frameAction B⁻¹ (frameAction B v) = v
      rw [← frameAction_mul, inv_mul_cancel, frameAction_one]
    right_inv := fun v => by
      change frameAction B (frameAction B⁻¹ v) = v
      rw [← frameAction_mul, mul_inv_cancel, frameAction_one] }

/-- Reuse the neutral quarter-turn calculation; no quotient hypothesis enters it. -/
abbrev eigenFrame := QuarterTurnEigenframe.eigenFrame

theorem eigenFrame_intertwines : ModePhaseGeometry.J * eigenFrame = eigenFrame * Q :=
  QuarterTurnEigenframe.eigenFrame_intertwines

variable (Index : Type*)

/-- The actual generated section return descends through the already invariant constant line. -/
def actualReturn (s : Particles.AdmittedAction.AdmittedState true Index) : Reduced →ₗ[ℂ] Reduced :=
  frameAction (tangentReturn true Index s)

theorem actualReturn_quotientMap (s : Particles.AdmittedAction.AdmittedState true Index) (f : Matter) :
    actualReturn Index s (quotientMap f) =
      quotientMap (HilbertPolya.NativeReturnResolvent.returnOperator s.val f) := rfl

def diagonalization (s : Particles.AdmittedAction.AdmittedState true Index) : Reduced ≃ₗ[ℂ] Reduced :=
  frameEquiv (frame true Index s * eigenFrame)

theorem actual_intertwining (s : Particles.AdmittedAction.AdmittedState true Index) (v : Reduced) :
    actualReturn Index s (diagonalization Index s v) =
      diagonalization Index s (frameAction Q v) := by
  change frameAction (tangentReturn true Index s) (frameAction (frame true Index s * eigenFrame) v) =
    frameAction (frame true Index s * eigenFrame) (frameAction Q v)
  rw [← frameAction_mul, ← frameAction_mul]
  congr 1
  have h := (FullModeCycle.frame_next Index s).symm.trans (ModePhaseGeometry.frame_next_right Index s)
  rw [← mul_assoc, h, mul_assoc, eigenFrame_intertwines, ← mul_assoc]

def actualDecomposition (s : Particles.AdmittedAction.AdmittedState true Index) :
    Reduced ≃ₗ[ℂ] ((k : Fin 4) → Block k) :=
  (diagonalization Index s).symm.trans decomposition

/-- The quotient multiplicities above belong to every admitted state's actual return. -/
theorem actual_decomposition_return (s : Particles.AdmittedAction.AdmittedState true Index)
    (v : Reduced) (k : Fin 4) :
    actualDecomposition Index s (actualReturn Index s v) k =
      FourCycleSectors.phase k • actualDecomposition Index s v k := by
  obtain ⟨w, rfl⟩ := (diagonalization Index s).surjective v
  rw [actual_intertwining]
  change decomposition ((diagonalization Index s).symm
    (diagonalization Index s (frameAction Q w))) k = _
  rw [LinearEquiv.symm_apply_apply]
  simpa only [actualDecomposition, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using
    canonical_decomposition_return w k

end Particles.ReducedCycleSectors
