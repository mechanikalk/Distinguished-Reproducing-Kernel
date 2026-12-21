import BranchTwinForce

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

/-- If the contacts of one live row fit in another row of the union
    of both faces, the two names agree up to reversal. -/
theorem branch_twin_include (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let gate := fun i j => Q i j ∨ Links K i j
    ∀ x y, (∃ t, Q x t) → (∀ i, Q x i → gate y i) →
      SameRow Q x y ∨ IntrinsicSum Q x y o := by
  intro gate
  rintro x y ⟨t,xt⟩ incl
  obtain ⟨u,v,xu,xv,tu,tv,uv⟩ := branch_twin_triple w ee x t xt
  exact branch_twin_force w ee face x y t u v xt xu xv (incl t xt) (incl u xu) (incl v xv)
    tu tv uv

#print axioms branch_twin_include
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
