import RHPowersSolution

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- Start with either one of the two faces. Its normalized links recover
    the input and allow the trace proof to run on the very same pair. -/
theorem powers_face (sol : rax_solution Q e K L) (ee : Q e e) :
    ∀ F : X → X → X → Prop, F = K ∨ F = L →
    let R := ContactLevel (Links F)
    let restored := (∃ x y, R x y) ∧
          (∀ x k t, R k t ↔ ∃ o d z, Origin R o ∧
            ActiveLink R x k d o ∧ ActiveLink R d o x z ∧ R t z) ∧
          (∀ e x, R e e → Contact.A R e x → ∃ U, (SameViews R U ∨ ∀ i j, ¬ U i j) ∧
            ∀ S, SameViews R S → ∀ a, Contact.A R e a →
              (S x a ↔ ReadThrough R U (ReadThrough R S U) e a))
    Equivalent Q R ∧ R e e ∧ rax_solution R e K L ∧
    restored ∧ PowerConclusions R e K L ∧
    hs_member K L (restored ∧ PowerConclusions R e K L ∧ ∀ Z, Z ↔ hs_member K L Z) := by
  intro F side R restored
  have pair : rax_solution (Links F) e K L :=
    side.elim (fun h => h.symm ▸ (hs_both_inputs sol).1) (fun h => h.symm ▸ (hs_both_inputs sol).2)
  obtain ⟨loop,again⟩ := axisread_level pair
  have same : Equivalent Q R := fun x y =>
    (unitrow_readback sol ee x y).trans (unitrow_readback again loop x y).symm
  have back : restored := polar_recover again loop
  have proved := powers_solution again
  have record := hs_member_rule again
  exact ⟨same,loop,again,back,proved,(record _).mp ⟨back,proved,record⟩⟩

#print axioms powers_face
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
