import RHLocalFourVolume
import RHLocalFourCubic


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F]

/-- On two coordinates the signed response determinant is the
    common action at every input and for every initial multiplier. -/
theorem volume_action (φ : Nat → F) (b a : F) :
    S (φ 0) b a ↔ a = b * determinant 2 (response φ) := by
  have det := response_volume 1 φ
  have eq : determinant 2 (response φ) = ((𝟙 + φ 0)*(𝟙 + φ 0))*(𝟙 + φ 0) := by
    refine det.trans ?_
    let d := 𝟙 + φ 0
    change d * (d * (d * 𝟙)) = (d*d)*d
    rw [mul1,mulA]
  rw [eq]
  exact Iff.rfl

/-- One nonzero observation at the calibrated cell already forces
    the number of columns. The determinant is evaluated by minors,
    independently of either kernel formula. -/
theorem volume_dimension (n : Nat) (φ : Nat → F) (unit : φ 0 = 𝟙)
    {b a : F} (live : b ≠ 𝟘) (cubic : S (φ 0) b a)
    (volume : a = b * determinant n (response φ)) : n = 2 := by
  have compare := ClaudeModel.mul_cancel live (volume.symm.trans ((volume_action φ b a).mp cubic))
  have three : determinant 2 (response φ) = twoPower F 3 := volume_at_unit 1 φ unit
  cases n with
  | zero =>
    have bad : twoPower F 0 = twoPower F 3 := compare.trans three
    exact (Nat.noConfusion (double_injective 0 3 bad))
  | succ k =>
    have eq := (volume_at_unit k φ unit).symm.trans (compare.trans three)
    exact Nat.succ.inj (double_injective _ _ eq)

/-- The universal cubic response law is equivalent to dimension
    two. Neither a candidate list nor a dimension bound is used. -/
theorem cubic_dimension_iff (F : Type) [Fld F] (n : Nat) :
    (∀ (φ : Nat → F) b a, S (φ 0) b a ↔ a = b * determinant n (response φ)) ↔ n = 2 := by
  constructor
  · intro law
    let φ := fun _ : Nat => (𝟙 : F)
    have obs : S (φ 0) 𝟙 (𝟙 * determinant n (response φ)) := (law φ _ _).mpr rfl
    exact volume_dimension n φ rfl Fld.one_ne_zero obs rfl
  rintro rfl
  exact volume_action

/-- Use opposite signs in the very same equation. The reciprocal
    branch includes the zero convention at its pole. -/
theorem volume_faces (n : Nat) (φ : Nat → F) (unit : φ 0 = 𝟙) :
    (S (φ 0) 𝟙 (determinant n (response φ)) ∧
      ∀ (ψ : Nat → F) b, (S (-(ψ 0)) b 𝟙 ∨ (b = 𝟘 ∧ ψ 0 = 𝟙)) ↔
        (𝟙 = b * determinant n (response (fun i => -(ψ i))) ∨
          (b = 𝟘 ∧ ψ 0 = 𝟙))) ↔ n = 2 := by
  constructor
  · rintro ⟨s,_⟩
    exact volume_dimension n φ unit Fld.one_ne_zero s (one_mul _).symm
  rintro rfl
  refine ⟨(volume_action φ _ _).mpr (one_mul _).symm,?_⟩
  intro ψ b
  have law := volume_action (fun i => -(ψ i)) b 𝟙
  exact ⟨fun q => q.imp law.mp id,fun q => q.imp law.mpr id⟩

/-- In four coordinates the compact table still obeys the scalar
    formula. At its unit the full response has a different determinant. -/
theorem volume_four (φ : Nat → F) (unit : φ 0 = 𝟙) :
    ¬ compact (e4 : Vec F) e4 (determinant 4 (response φ)) := by
  intro compactHit
  have eq : φ 0 = h4 e4 e4 := unit.trans (show h4 (e4 : Vec F) e4 = 𝟙 from loop).symm
  have s : S (φ 0) 𝟙 (determinant 4 (response φ)) := by rw [eq]; exact compactHit
  have bad := volume_dimension 4 φ unit Fld.one_ne_zero s (one_mul _).symm
  exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj bad))

#print axioms volume_action
#print axioms volume_dimension
#print axioms cubic_dimension_iff
#print axioms volume_faces
#print axioms volume_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
