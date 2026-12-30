import RHCarriedFrame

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

variable {K L : X → X → X → Prop} {g h : X}
variable {R S T : X → X → Prop} {A B C E F G H I J N U V W Y Z : X}

/-- Prescribe just the two frame images. No period, adjoint or
    instruction for future events occurs here. -/
def FrameTurn (Q : X → X → Prop) (o : X) (K : X → X → X → Prop)
    (u v : X) (R : X → X → Prop) :=
  TableAction K R ∧ R v u ∧ ∃ x, R u x ∧ IntrinsicSum Q v x o

theorem turn_build (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : CarriedFrame Q e o f d u v) :
    ∃ R, FrameTurn Q o K u v R ∧ FrameTurn Q o L u v R := by
  obtain ⟨x,vx,_⟩ := (an_group w).inverse v
  obtain ⟨R,r,g,a,b⟩ := frame_action w k' l' s.1 (carried_next w s vx).1
  exact ⟨R,⟨r,b,x,a,vx⟩,g,b,x,a,vx⟩

theorem turn_unique (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : CarriedFrame Q e o f d u v)
    (r : FrameTurn Q o K u v R) (t : FrameTurn Q o K u v S) : Equivalent R S := by
  obtain ⟨a,b,x,c,vx⟩ := r
  obtain ⟨g,h,y,m,vy⟩ := t
  have j := g.respects am_refl ((hs_point_rows w k' l' y x).2.mp (an_unique w vy vx)) m
  exact frame_action_unique w k' l' (carried_next w s vx).1 a g c b j h

theorem action_opposite (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (r : TableAction K R) (xy : R x y) (xp : IntrinsicSum Q x p o)
    (yq : IntrinsicSum Q y q o) : R p q := by
  obtain ⟨v,pv⟩ := r.total p
  have oo := frame_origin w k' l' r (x:=o) am_refl
  have yv := (hs_action_linear w k' l' r).2.2.1 xy pv oo xp
  exact r.respects am_refl ((hs_point_rows w k' l' v q).2.mp (an_unique w yv yq)) pv

/-- A carried frame regenerates exactly the same transformation. -/
theorem turn_regenerate (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : CarriedFrame Q e o f d u v) (r : FrameTurn Q o K u v R)
    (ux : R u x) :
    CarriedFrame Q e o f d x u ∧ FrameTurn Q o K x u R ∧
      ∀ S, FrameTurn Q o K x u S → Equivalent S R := by
  obtain ⟨a,b,y,uy,vy⟩ := r
  have vx := (ag_rows w am_refl ((hs_action_linear w k' l' a).2.1 uy ux) am_refl).mp vy
  obtain ⟨q,uq,_⟩ := (an_group w).inverse u
  have t := carried_next w s vx
  have h : FrameTurn Q o K x u R := ⟨a,ux,q,action_opposite w k' l' a b vx uq,uq⟩
  exact ⟨t,h,fun _ g => turn_unique w k' l' t g h⟩

theorem frame_square (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : CarriedFrame Q e o f d u v) (r : FrameTurn Q o K u v R) :
    ∀ x y, Chain R R x y ↔ IntrinsicSum Q x y o := by
  let T := fun x y => IntrinsicSum Q x y o
  have act : TableAction K T := by
    refine hs_pair_to_action w k' l' ?_ ?_ ?_
    · intro x
      obtain ⟨p,xp,_⟩ := (an_group w).inverse x
      exact ⟨p,xp⟩
    · exact fun h g => (ag_rows w am_refl g am_refl).mp h
    exact fun a b => hs_two_negatives w a b
  obtain ⟨a,b,q,uq,vq⟩ := r
  obtain ⟨p,up,_⟩ := (an_group w).inverse u
  have t : PlaneFrame Q e o e p q :=
    ⟨s.1.1,hs_two_negatives w up up s.1.2.1,hs_two_negatives w vq vq s.1.2.2.1,
      hs_two_negatives w up vq s.1.2.2.2⟩
  have qp := action_opposite w k' l' a b vq up
  exact frame_action_unique w k' l' t (action_chain a a) act ⟨q,uq,qp⟩ ⟨u,b,uq⟩ up vq

#print axioms FrameTurn
#print axioms turn_build
#print axioms turn_unique
#print axioms action_opposite
#print axioms turn_regenerate
#print axioms frame_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
