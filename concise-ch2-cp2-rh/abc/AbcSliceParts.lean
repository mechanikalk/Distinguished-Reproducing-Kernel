import AbcSliceFactor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The prime images force the split c=G F z and all four rows.
    F consists of the primes that disappear on the first removal. -/
def AbcSliceParts (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ c, rc_count Q e o c → (¬ SameRow Q c o) →
    ∃ E z G F, AbcRadical Q e o c E ∧ rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
      am_mul Q e o E z c ∧ AbcRadical Q e o z G ∧ rc_count Q e o F ∧
      (¬ SameRow Q F o) ∧ am_mul Q e o G F E ∧
      (∀ p, CountPrime Q e o p →
        (CountDvd Q e o p F ↔ CountDvd Q e o p c ∧ ¬ CountDvd Q e o p z)) ∧
      ∀ d A y B H, SameRow Q c d → AbcRadical Q e o d A → rc_count Q e o y →
        am_mul Q e o A y d → AbcRadical Q e o y B → am_mul Q e o B H A →
        SameRow Q E A ∧ SameRow Q z y ∧ SameRow Q G B ∧ SameRow Q F H

theorem abc_slice_parts (w : rw_marked Q e o f M D P) : AbcSliceParts Q e o := by
  intro c hc nc
  obtain ⟨E,rc⟩ := abc_radical_exists w hc nc
  obtain ⟨z,hz,nz,Ez,_⟩ := abc_repeat w hc nc rc
  obtain ⟨G,rz⟩ := abc_radical_exists w hz nz
  obtain ⟨F,hF,nF,GF,_⟩ := abc_slice_factor w hc nc hz rc Ez rz
  refine ⟨E,z,G,F,rc,hz,nz,Ez,rz,hF,nF,GF,fun _ =>
    abc_slice_factor_prime w hc nc hz rc rz hF GF,?_⟩
  intro d A y B H same rd hy Ay ry BH
  have EA := abc_radical_unique w rc rd same
  have zy := abc_repeat_leg_unique w nc ⟨hz,E,rc,Ez⟩ ⟨hy,A,rd,Ay⟩ same
  have GB := abc_radical_unique w rz ry zy
  have nG := ((abc_radical_iff w hz nz).mp rz).2.1
  exact ⟨EA,zy,GB,(am_cancel w nG GF (am_move w BH (am_rev GB) am_refl am_refl)).mpr EA⟩

#print axioms AbcSliceParts
#print axioms abc_slice_parts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
