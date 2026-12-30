import BIvSame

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

/-- The original family and the family after insertion are both
    preserved, including the signs of the selected points. -/
theorem biv_fresh (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (eq : BOAgree Q e o F G)
    (test : BSgFresh Q e o A B C F x y) : BSgFresh Q e o A B C G x y := by
  intro a b ca pt
  obtain ⟨i,H,list,inside,ab,yes,no⟩ := test a b ca pt
  have rev : BOAgree Q e o G F := fun _ _ _ hi ni left right =>
    am_rev (eq _ _ _ hi ni right left)
  exact ⟨i,H,list,inside,ab,biv_fit w data eq yes,fun hit => no (biv_fit w out rev hit)⟩

theorem biv_meet (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (eq : BOAgree Q e o F G)
    (test : BSgMeet Q e o A B n t C F x y) : BSgMeet Q e o A B n t C G x y := by
  refine ⟨biv_fresh w data out eq test.1,?_⟩
  intro a b xa pt fresh
  have rev : BOAgree Q e o G F := fun _ _ _ hi ni left right =>
    am_rev (eq _ _ _ hi ni right left)
  obtain ⟨u,v,z,c,yu,yz,tu,tz,pu,pz,first,next⟩ :=
    test.2 a b xa pt (biv_fresh w out data rev fresh)
  exact ⟨u,v,z,c,yu,yz,tu,tz,pu,pz,biv_fresh w data out eq first,biv_fresh w data out eq next⟩

/-- Keep the entire ordered construction, including its terminal
    span and list. No further choice of witnesses is necessary. -/
theorem biv_build (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (eq : BOAgree Q e o F G)
    (build : BSgBuild Q e o A B n t F C H) : BSgBuild Q e o A B n t G C H := by
  intro R start step
  exact build R start (fun I J x y prev pt test =>
    step I J x y prev pt (biv_meet w data out eq test))

theorem biv_realize (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (eq : BOAgree Q e o F G)
    (yes : BSgRealize Q e o A B n t F) : BSgRealize Q e o A B n t G := by
  obtain ⟨C,H,build,fit⟩ := yes
  exact ⟨C,H,biv_build w data out eq build,biv_fit w data eq fit⟩

#print axioms biv_fresh
#print axioms biv_meet
#print axioms biv_build
#print axioms biv_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
