import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! Concrete unitary groups and their determinant characters. -/
noncomputable section
set_option autoImplicit false
namespace Particles.UnitaryTools
open Matrix

abbrev U (n : Type*) [Fintype n] [DecidableEq n] := Matrix.unitaryGroup n ℂ
abbrev CarrierIndex := Fin 2 ⊕ Fin 1
abbrev FrameIndex := Fin 2

variable (n : Type*) [Fintype n] [DecidableEq n]

def det : U n →* Circle where
  toFun A := ⟨A.val.det, mem_sphere_zero_iff_norm.mpr
    (CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary A.property))⟩
  map_one' := Circle.ext (Matrix.det_one)
  map_mul' A B := Circle.ext (Matrix.det_mul A.val B.val)

@[simp] theorem coe_det (A : U n) : ((det n A : Circle) : ℂ) = A.val.det := rfl

abbrev SU := (det n).ker

def scalar : Circle →* U n where
  toFun z := ⟨(z : ℂ) • 1, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change ((z : ℂ) • (1 : Matrix n n ℂ)).conjTranspose * ((z : ℂ) • 1) = 1
    rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, one_mul,
      smul_smul]
    have hz : star (z : ℂ) * (z : ℂ) = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
      exact inv_mul_cancel₀ z.coe_ne_zero
    rw [hz, one_smul]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' z w := Subtype.ext (by
    change ((z * w : Circle) : ℂ) • (1 : Matrix n n ℂ) =
      ((z : ℂ) • 1) * ((w : ℂ) • 1)
    simp [smul_smul, mul_comm])

@[simp] theorem scalar_val (z : Circle) : (scalar n z).val = (z : ℂ) • 1 := rfl

@[simp] theorem det_scalar (z : Circle) : det n (scalar n z) = z ^ Fintype.card n := by
  apply Circle.ext
  simp [det]

theorem scalar_commute (z : Circle) (A : U n) : Commute (scalar n z) A := by
  show scalar n z * A = A * scalar n z
  apply Subtype.ext
  change ((z : ℂ) • 1) * A.val = A.val * ((z : ℂ) • 1)
  simp

/-- The conjugate frame is the dual representation for a unitary frame. -/
def conjugate : U n →* U n where
  toFun := Matrix.UnitaryGroup.map_star
  map_one' := Subtype.ext (by
    change (1 : Matrix n n ℂ).map (starRingEnd ℂ) = 1
    exact (starRingEnd ℂ).mapMatrix.map_one)
  map_mul' A B := Subtype.ext (by
    change (A.val * B.val).map (starRingEnd ℂ) =
      A.val.map (starRingEnd ℂ) * B.val.map (starRingEnd ℂ)
    exact (starRingEnd ℂ).mapMatrix.map_mul A.val B.val)

@[simp] theorem conjugate_twice (A : U n) : conjugate n (conjugate n A) = A := by
  apply Subtype.ext
  ext i j
  simp [conjugate, Matrix.UnitaryGroup.map_star]

@[simp] theorem det_conjugate (A : U n) : det n (conjugate n A) = (det n A)⁻¹ := by
  apply Circle.ext
  rw [Circle.coe_inv_eq_conj]
  change (A.val.map star).det = star A.val.det
  exact (RingHom.map_det (starRingEnd ℂ) A.val).symm

/-- A sixth root is constructed on the circle; its existence is not a premise. -/
def sixthRoot (z : Circle) : Circle := Circle.exp (Complex.arg z / 6)

theorem sixthRoot_pow (z : Circle) : sixthRoot z ^ 6 = z := by
  rw [sixthRoot, ← Circle.exp_natCast_mul]
  convert Circle.exp_arg z using 1
  congr 1
  ring

end Particles.UnitaryTools
