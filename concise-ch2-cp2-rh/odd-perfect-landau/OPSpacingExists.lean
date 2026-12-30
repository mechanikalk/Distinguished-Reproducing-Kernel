import OPSpacingThree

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


/-- More than one mark gives an actual positive half-gap. The same
    input cannot support distinct marks at this cofactor. -/
theorem op_spacing_exists {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S t v)
    (et : Smaller Q e o e t) (all : ∀ p, S p → OPNestRead Q e o d b p q) :
    ∃ h r s, OPSpacingPair Q e o d b S h r s := by
  have nt : ¬ SameRow Q t o := fun eq =>
    read_no_back w et ⟨e,count_one w,an_swap w ((rc_add_zero w eq).mpr am_refl)⟩
  obtain ⟨p,sp⟩ := op_crowd_row prod nt
  obtain ⟨hp,hq,x,a,n,hx,bx,dx,xp,xx,ae,pq⟩ := all p sp
  obtain ⟨U,i,u,drop,rest,it,_⟩ := op_row_strip w prod sp hp.1
  have ni : ¬ SameRow Q i o := fun eq =>
    read_no_back w et ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_rev ((rc_add_zero w eq).mp (an_swap w it)))⟩
  obtain ⟨r,ur⟩ := op_crowd_row rest ni
  obtain ⟨sr,rp⟩ := (drop r).mp ur
  obtain ⟨_,_,z,c,s,hz,bz,dz,zr,zz,ce,rq⟩ := all r sr
  have left : OPSpacingAt Q e o d b S x n := ⟨hx,bx,dx,a,p,xx,ae,sp,xp,q,hq,pq⟩
  have right : OPSpacingAt Q e o d b S z s := ⟨hz,bz,dz,c,r,zz,ce,sr,zr,q,hq,rq⟩
  rcases op_spacing_compare w hq hx xx ae pq hz zz ce rq rp with xz|zx
  · obtain ⟨h,g,pair⟩ := op_spacing_pair w two left right xz
    exact ⟨h,g,s,pair⟩
  obtain ⟨h,g,pair⟩ := op_spacing_pair w two right left zx
  exact ⟨h,g,n,pair⟩

#print axioms op_spacing_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
