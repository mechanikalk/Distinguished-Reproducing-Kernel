import BGeReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The positive triangular total lies between half the square and the square. -/
theorem bgb_triangle (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (xx : am_mul Q e o n n z)
    (tri : BOTotal Q e o (BAOnes Q e) n t) (tt : IntrinsicSum Q t t u) :
    rc_count Q e o t ∧ ¬ SameRow Q t o ∧ Within Q e o t z ∧ Within Q e o z u := by
  obtain ⟨ht,tz⟩ := bcn_tri w hn tri xx
  have zn := ba_triangle_double w xx tri tt
  refine ⟨ht,?_,tz,n,hn,zn⟩
  intro to'
  have uo := am_trans (am_rev ((rc_add_zero w to').mp tt)) to'
  exact nn (ro_proper w (roc_nonnegative w (count_mul w hn hn xx)) (roc_nonnegative w hn)
    ((ag_rows w am_refl am_refl uo).mp zn)).2

#print axioms bgb_triangle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
