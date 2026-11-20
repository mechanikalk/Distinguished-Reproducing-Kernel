import Particles.ChargeDescent

/-! Tensor representations and the exact central-character descent test.
The basic representations are constructed here; no particle-admissibility rule
or preferred integer charge representative is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Particles.TensorCharge
open Particles.UnitaryTools Particles.RankPairQuotient Particles.ChargeDescent
open scoped Kronecker

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def tensor (A : U I) (B : U J) : U (I × J) :=
  ⟨A.val ⊗ₖ B.val, Matrix.kronecker_mem_unitary A.property B.property⟩

theorem tensor_one : tensor (1 : U I) (1 : U J) = 1 := by
  apply Subtype.ext
  exact Matrix.one_kronecker_one

theorem tensor_mul (A C : U I) (B D : U J) :
    tensor (A * C) (B * D) = tensor A B * tensor C D := by
  apply Subtype.ext
  exact Matrix.mul_kronecker_mul A.val C.val B.val D.val

theorem tensor_scalar (z w : Circle) :
    tensor (scalar I z) (scalar J w) = scalar (I × J) (z * w) := by
  apply Subtype.ext
  change ((z : ℂ) • (1 : Matrix I I ℂ)) ⊗ₖ ((w : ℂ) • (1 : Matrix J J ℂ)) = _
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
  rfl

def tensorRep (ρ : Cover →* U I) (σ : Cover →* U J) : Cover →* U (I × J) where
  toFun x := tensor (ρ x) (σ x)
  map_one' := by rw [map_one, map_one]; exact tensor_one
  map_mul' x y := by rw [map_mul, map_mul]; exact tensor_mul _ _ _ _

/-- Triality/weak-center/integer-weight labels mean this precise central action.
This predicate is a test on a supplied representation, never a construction axiom. -/
def HasCentralWeights (ρ : Cover →* U I) (t w k : ℤ) : Prop :=
  ∀ z : mu6, ρ (central z) = scalar I (z.val ^ (k - 2*t - 3*w))

theorem weighted_descent [Nonempty I] (ρ : Cover →* U I) (t w k : ℤ)
    (h : HasCentralWeights ρ t w k) :
    Descends ρ ↔ Particles.ChargeArithmetic.centralCongruence t w k := by
  rw [descends_iff_central, centralCongruence_iff, ← sixth_root_character_iff]
  apply forall_congr'
  intro z
  rw [h z, scalar_eq_one_iff]

/-- The tensor rule is derived from the actual tensor action. -/
theorem tensor_weights (ρ : Cover →* U I) (σ : Cover →* U J)
    (t w k t' w' k' : ℤ) (hρ : HasCentralWeights ρ t w k)
    (hσ : HasCentralWeights σ t' w' k') :
    HasCentralWeights (tensorRep ρ σ) (t + t') (w + w') (k + k') := by
  intro z
  change tensor (ρ (central z)) (σ (central z)) = _
  rw [hρ z, hσ z, tensor_scalar, ← zpow_add]
  congr 2
  ring

theorem color_weights (k : ℤ) : HasCentralWeights (colorWeight k) 1 0 k := by
  intro z
  simpa using colorWeight_central k z

theorem frame_weights (k : ℤ) : HasCentralWeights (frameWeight k) 0 1 k := by
  intro z
  simpa using frameWeight_central k z

def bifundamental (k : ℤ) : Cover →* U (CarrierIndex × FrameIndex) :=
  tensorRep (colorWeight k) (frameWeight 0)

theorem bifundamental_weights (k : ℤ) : HasCentralWeights (bifundamental k) 1 1 k := by
  simpa using tensor_weights (colorWeight k) (frameWeight 0) 1 0 k 0 1 0
    (color_weights k) (frame_weights 0)

theorem bifundamental_descends (k : ℤ) :
    Descends (bifundamental k) ↔ (6 : ℤ) ∣ k - 5 := by
  rw [weighted_descent _ 1 1 k (bifundamental_weights k), centralCongruence_iff]
  omega

/-- Basic constructions reproduce the congruence classes, without choosing a finite list. -/
theorem basic_descent_classes (k : ℤ) :
    (Descends (lineWeight k) ↔ (6 : ℤ) ∣ k) ∧
    (Descends (colorWeight k) ↔ (6 : ℤ) ∣ k - 2) ∧
    (Descends (frameWeight k) ↔ (6 : ℤ) ∣ k - 3) ∧
    (Descends (bifundamental k) ↔ (6 : ℤ) ∣ k - 5) :=
  ⟨lineWeight_descends k, colorWeight_descends k, frameWeight_descends k,
    bifundamental_descends k⟩

end Particles.TensorCharge
