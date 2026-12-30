import OPSpacingGCD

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


/-- The input of a mark from S and its returned norm. Only
    divisibility by the mark is tested. No cofactor is specified. -/
def OPSpacingAt (Q : X → X → Prop) (e o d b : X) (S : X → Prop) (x n : X) : Prop :=
  rc_count Q e o x ∧ Smaller Q e o b x ∧ CountDvd Q e o d x ∧
    ∃ a p, am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ S p ∧
      Smaller Q e o x p ∧ CountDvd Q e o p n

/-- The last norm s and the reading r = h(h²+1) from a positive
    half-gap h between two inputs in the same family. -/
def OPSpacingPair (Q : X → X → Prop) (e o d b : X) (S : X → Prop) (h r s : X) : Prop :=
  rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
    ∃ x n y z a u, OPSpacingAt Q e o d b S x n ∧ OPSpacingAt Q e o d b S z s ∧
      IntrinsicSum Q x h y ∧ IntrinsicSum Q y h z ∧ am_mul Q e o h h a ∧
      IntrinsicSum Q a e u ∧ am_mul Q e o h u r

variable {S : X → Prop}

theorem op_spacing_half (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (left : OPSpacingAt Q e o d b S x n) (right : OPSpacingAt Q e o d b S z s)
    (xz : Smaller Q e o x z) :
    ∃ h y, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧ IntrinsicSum Q x h y ∧ IntrinsicSum Q y h z := by
  obtain ⟨j,hj,nj,xj⟩ := xz
  obtain ⟨h,hh,dh⟩ := cd_diff w (rc_succ (count_one w) two) hj left.2.2.1 right.2.2.1 xj
  obtain ⟨y,xh⟩ := (an_group w).reversible.toProbeSum.total x h
  have yh := an_swap w (az_rotate w ((ri_double w two).mp dh) (an_swap w xh) (an_swap w xj))
  exact ⟨h,y,hh,fun ho => nj ((am_zero w dh).mpr (.inr ho)),xh,yh⟩

theorem op_spacing_pair (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (left : OPSpacingAt Q e o d b S x n) (right : OPSpacingAt Q e o d b S z s)
    (xz : Smaller Q e o x z) :
    ∃ h r, OPSpacingPair Q e o d b S h r s := by
  obtain ⟨h,y,hh,nh,xh,yh⟩ := op_spacing_half w two left right xz
  obtain ⟨a,ha,sq⟩ := cd_mul w hh hh
  obtain ⟨u,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  obtain ⟨r,_,hu⟩ := cd_mul w hh (rc_succ ha ae)
  exact ⟨h,r,hh,nh,
    x,n,y,z,a,u,left,right,xh,yh,sq,ae,hu⟩

/-- Every realization of a selected row gives the same cofactor. -/
theorem op_spacing_at (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (all : ∀ p, S p → OPNestRead Q e o d b p q) (hit : OPSpacingAt Q e o d b S x n) :
    ∃ a p, am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o p ∧
      Smaller Q e o x p ∧ am_mul Q e o p q n := by
  obtain ⟨hx,_,dx,a,p,xx,ae,sp,xp,r,hr,pr⟩ := hit
  obtain ⟨hp,hq,y,c,m,hy,_,dy,yp,yy,ce,pq⟩ := all p sp
  have rq := op_nest_threshold_unique w two hp am_refl hx dx xp xx ae hr pr hy dy yp yy ce hq pq
  exact ⟨a,p,xx,ae,hp,xp,am_move w pr am_refl rq am_refl⟩

#print axioms OPSpacingAt
#print axioms OPSpacingPair
#print axioms op_spacing_half
#print axioms op_spacing_pair
#print axioms op_spacing_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
