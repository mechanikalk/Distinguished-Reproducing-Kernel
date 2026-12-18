import RHLocalFourWitness

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Double

/-- The same density m normalizes the diagonal and the full response.
    The measure weight μ is defined relative to that diagonal.
    There is no dimension bound in the test. -/
theorem step_volume {F : Type} [Fld F] (n : Nat) (φ : Nat → F) (unit : φ 0 = 𝟙) :
    (∃ a m μ : F, Double.S (φ 0) 𝟙 a ∧ a * m = 𝟙 ∧
       determinant n (response φ) * m = 𝟙 ∧ a * μ = m ∧ μ = m * m) ↔ n = 2 := by
  constructor
  · rintro ⟨a,m,_,cubic,am,dm,_⟩
    have live : m ≠ 𝟘 := fun z =>
      Fld.one_ne_zero (am.symm.trans ((congrArg (fun t => a*t) z).trans (Fld.mul_zero a)))
    have same : a = determinant n (response φ) := ClaudeModel.mul_cancel live
      ((mulC _ _).trans (am.trans (dm.symm.trans (mulC _ _))))
    exact volume_dimension n φ unit Fld.one_ne_zero cubic (same.trans (one_mul _).symm)
  rintro rfl
  let d := 𝟙 + φ 0
  have nd : d ≠ 𝟘 := by
    unfold d
    rw [unit]
    exact double_nonzero
  let a := (d * d) * d
  have live : a ≠ 𝟘 := ClaudeModel.mul_ne (ClaudeModel.mul_ne nd nd) nd
  have cubic : Double.S (φ 0) 𝟙 a := (one_mul a).symm
  have same := ((volume_action φ 𝟙 a).mp cubic).trans (one_mul _)
  let m := Fld.inv a
  have am : a * m = 𝟙 := mulI live
  refine ⟨a,m,m*m,cubic,am,?_,?_,rfl⟩
  · exact (congrArg (fun t => t*m) same.symm).trans am
  rw [← mulA,am,one_mul]

/-- The returned weight can be eliminated from the dimension test.
    Only the two normalizations of the same metric density are needed. -/
theorem step_normalization (n : Nat) (φ : Nat → Concise.FieldModel.Euclid.Complex)
    (unit : φ 0 = 𝟙) :
    (∃ a m, Double.S (φ 0) 𝟙 a ∧ a * m = 𝟙 ∧
      determinant n (response φ) * m = 𝟙) ↔ n = 2 := by
  constructor
  · rintro ⟨a,m,s,am,dm⟩
    exact (step_volume n φ unit).mp ⟨a,m,m*m,s,am,dm,by rw [← mulA,am,one_mul],rfl⟩
  intro two
  obtain ⟨a,m,_,s,am,dm,_⟩ := (step_volume n φ unit).mpr two
  exact ⟨a,m,s,am,dm⟩

#print axioms step_volume
#print axioms step_normalization
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
