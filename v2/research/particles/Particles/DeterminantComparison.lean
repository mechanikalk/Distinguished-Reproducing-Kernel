import Particles.SharedCarrierFrame

/-! Automorphisms of the derived determinant comparison. This is a finite
readout symmetry. It is not asserted to be the symmetry group of all state data. -/
noncomputable section
set_option autoImplicit false
namespace Particles.DeterminantComparison
open Particles.UnitaryTools

abbrev Pair := U CarrierIndex × U FrameIndex

/-- Character on the ratio of carrier and frame determinant lines. -/
def character : Pair →* Circle where
  toFun p := det CarrierIndex p.1 / det FrameIndex p.2
  map_one' := by simp
  map_mul' p q := by simp [mul_div_mul_comm]

abbrev Group := character.ker

theorem mem_group (p : Pair) : p ∈ Group ↔ det CarrierIndex p.1 = det FrameIndex p.2 := by
  change det CarrierIndex p.1 / det FrameIndex p.2 = 1 ↔
    det CarrierIndex p.1 = det FrameIndex p.2
  exact div_eq_one

/-- Preserving any nonzero comparison is exactly the character-kernel condition. -/
theorem fixes_comparison_iff (p : Pair) (v : ℂ) (hv : v ≠ 0) :
    (character p : ℂ) * v = v ↔ p ∈ Group := by
  constructor
  · intro h
    have hc : (character p : ℂ) = 1 := mul_right_cancel₀ hv (h.trans (one_mul v).symm)
    exact Circle.coe_eq_one.mp hc
  · intro h
    change character p = 1 at h
    rw [h, Circle.coe_one, one_mul]

/-- The actual shared carrier/frame action lands in the derived readout symmetry. -/
def shared : U FrameIndex →* Group where
  toFun A := ⟨(SharedCarrierFrame.carrier A, A), (mem_group _).mpr
    (SharedCarrierFrame.carrier_det A)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' A B := Subtype.ext (by simp)

/-- Exact extent of the existing action: the carrier is determined by the frame. -/
theorem in_shared_range_iff (p : Group) :
    p ∈ shared.range ↔ p.val.1 = SharedCarrierFrame.carrier p.val.2 := by
  constructor
  · rintro ⟨A, rfl⟩
    rfl
  · intro h
    refine ⟨p.val.2, ?_⟩
    apply Subtype.ext
    exact Prod.ext h.symm rfl

/-- The paper's product convention uses the conjugate (dual) frame. -/
def productCharacter : Pair →* Circle where
  toFun p := det CarrierIndex p.1 * det FrameIndex p.2
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _

abbrev ProductGroup := productCharacter.ker

def dualPair : Pair →* Pair := (MonoidHom.id (U CarrierIndex)).prodMap (conjugate FrameIndex)

@[simp] theorem dualPair_twice (p : Pair) : dualPair (dualPair p) = p := by
  apply Prod.ext <;> simp [dualPair]

theorem productCharacter_dual (p : Pair) : productCharacter (dualPair p) = character p := by
  simp [productCharacter, dualPair, character, div_eq_mul_inv]

def dualEquiv : Group ≃* ProductGroup where
  toFun p := ⟨dualPair p.val, by
    change productCharacter (dualPair p.val) = 1
    rw [productCharacter_dual]
    exact p.property⟩
  invFun p := ⟨dualPair p.val, by
    change character (dualPair p.val) = 1
    rw [← productCharacter_dual, dualPair_twice]
    exact p.property⟩
  left_inv p := Subtype.ext (dualPair_twice p.val)
  right_inv p := Subtype.ext (dualPair_twice p.val)
  map_mul' p q := Subtype.ext (dualPair.map_mul p.val q.val)

end Particles.DeterminantComparison
