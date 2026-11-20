import Particles.FullModeColor

/-! Joint carrier/frame sectors are extracted from the actual placement law.
The two tangent columns transform together by the dual frame action. -/
noncomputable section
set_option autoImplicit false
namespace Particles.FullModeSectors
open Particles.UnitaryTools Particles.FullModeCoordinates
open Drk.FPL

variable (Index : Type*)

def tangent (x : Space Index) : Matrix CarrierIndex FrameIndex ℂ :=
  fun i j => x.1 i (.inl j)
def distinguished (x : Space Index) : CarrierIndex → ℂ := fun i => x.1 i (.inr 0)

/-- An invertible split of all placement entries along the existing carrier sum. -/
def placementDecomposition : Placement ≃ₗ[ℂ]
    (Matrix CarrierIndex FrameIndex ℂ) × (CarrierIndex → ℂ) where
  toFun W := (fun i j => W i (.inl j), fun i => W i (.inr 0))
  invFun v := fun i => Sum.elim (v.1 i) (fun _ => v.2 i)
  left_inv W := by
    funext i j
    rcases j with j | j
    · rfl
    · fin_cases j; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inverse_carrier (B : U FrameIndex) :
    (SharedCarrierFrame.carrier B)⁻¹.val =
      Matrix.fromBlocks B.val.conjTranspose 0 0 1 := by
  change (IntrinsicDeterminantLine.carrier B.val 1).conjTranspose = _
  simp [IntrinsicDeterminantLine.carrier, Matrix.fromBlocks_conjTranspose]

theorem tangent_action (p : DeterminantComparison.Group) (x : Space Index) :
    tangent Index (representation Index p x) = p.val.1.val * tangent Index x * p.val.2.val.conjTranspose := by
  change (fun i j => (p.val.1.val * x.1 * (SharedCarrierFrame.carrier p.val.2)⁻¹.val) i (.inl j)) = _
  rw [inverse_carrier]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, tangent]

theorem distinguished_action (p : DeterminantComparison.Group) (x : Space Index) :
    distinguished Index (representation Index p x) = p.val.1.val.mulVec (distinguished Index x) := by
  change (fun i => (p.val.1.val * x.1 * (SharedCarrierFrame.carrier p.val.2)⁻¹.val) i (.inr 0)) = _
  rw [inverse_carrier]
  funext i
  simp [Matrix.mul_apply, Fintype.sum_sum_type, distinguished, Matrix.mulVec, dotProduct]

theorem frame_action (p : DeterminantComparison.Group) (x : Space Index) :
    (representation Index p x).2.1 = p.val.2.val * x.2.1 := rfl

theorem frame_column_action (p : DeterminantComparison.Group) (x : Space Index)
    (j : FrameIndex) :
    (fun i => (representation Index p x).2.1 i j) =
      p.val.2.val.mulVec (fun i => x.2.1 i j) := rfl

theorem frame_multiplicity : Fintype.card FrameIndex = 2 := by decide

/-- The color double-column and single-column dimensions are forced by placement. -/
theorem placement_dimensions :
    (Module.finrank ℂ (Matrix CarrierIndex FrameIndex ℂ),
      Module.finrank ℂ (CarrierIndex → ℂ)) = (6, 3) := by
  apply Prod.ext
  · change Module.finrank ℂ (CarrierIndex → FrameIndex → ℂ) = 6
    rw [Module.finrank_pi_fintype]
    simp
  · simp

/-- Cover convention: P=z²A and B=z³V; the tangent block is a dual frame tensor. -/
theorem covering_tangent (x : RankPairQuotient.Cover) (v : Space Index) :
    tangent Index (representation Index (RankPairQuotient.cover x) v) =
      ((x.2.2 : ℂ)^2 * star ((x.2.2 : ℂ)^3)) •
        (x.1.val.val * tangent Index v * x.2.1.val.val.conjTranspose) := by
  rw [tangent_action]
  change (((x.2.2 ^ 2 : Circle) : ℂ) • 1 * x.1.val.val) * tangent Index v *
    ((((x.2.2 ^ 3 : Circle) : ℂ) • 1 * x.2.1.val.val).conjTranspose) = _
  simp [Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_comm]

theorem tangent_scalar_weight (z : Circle) :
    (z : ℂ)^2 * star ((z : ℂ)^3) = (z : ℂ)^(-1 : ℤ) := by
  rw [star_pow, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  simp only [zpow_neg, zpow_one]
  field_simp

theorem covering_distinguished (x : RankPairQuotient.Cover) (v : Space Index) :
    distinguished Index (representation Index (RankPairQuotient.cover x) v) =
      (x.2.2 : ℂ)^2 • x.1.val.val.mulVec (distinguished Index v) := by
  rw [distinguished_action]
  change ((((x.2.2 ^ 2 : Circle) : ℂ) • 1) * x.1.val.val).mulVec _ = _
  simp [Matrix.smul_mulVec]

theorem covering_frame (x : RankPairQuotient.Cover) (v : Space Index) :
    (representation Index (RankPairQuotient.cover x) v).2.1 =
      (x.2.2 : ℂ)^3 • (x.2.1.val.val * v.2.1) := by
  change (((x.2.2 ^ 3 : Circle) : ℂ) • 1 * x.2.1.val.val) * v.2.1 = _
  simp

/-- All retained section blocks keep their previously derived weights. -/
theorem covering_content (x : RankPairQuotient.Cover) (v : Space Index) (i : Index) (d : Fin 4) :
    MatterDecomposition.decomposition ((representation Index (RankPairQuotient.cover x) v).2.2 i) d =
      (star (x.2.2 : ℂ)) ^ (3 * d.val) •
        MatterDecomposition.blockTransport x.2.1.val d (MatterDecomposition.decomposition (v.2.2 i) d) :=
  MatterWeights.covering_block_action x (v.2.2 i) d

end Particles.FullModeSectors
