import BranchScaleSquare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Enlarge a bound without changing the count it bounds. -/
theorem branch_scale_widen (w : rw_marked Q e o f M D P) :
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    ∀ a b c, within b a → rc_count Q e o b → ¬ ro_less Q e o c b → within c a := by
  intro within
  intro a b c ab hb bc
  refine ⟨ab.1,?_⟩
  intro ca
  rcases ro_total w (rc_self w ab.1) (rc_self w hb) with eq|lt|gt
  · exact bc (ro_lt_rows w ca am_refl eq)
  · exact bc (ro_trans w ca lt)
  exact ab.2 gt

#print axioms branch_scale_widen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
