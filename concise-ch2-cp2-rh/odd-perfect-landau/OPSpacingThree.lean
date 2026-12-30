import OPSpacingPair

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

/-- At a fixed cofactor, equal inputs give equal marks by cancellation. -/
theorem op_spacing_compare (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e n) (pq : am_mul Q e o p q n)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y c)
    (ce : IntrinsicSum Q c e s) (rq : am_mul Q e o r q s)
    (rp : ¬ SameRow Q r p) : Smaller Q e o x y ∨ Smaller Q e o y x := by
  rcases op_bound w hx hy with ⟨i,hi,xi⟩|yx
  · refine .inl ⟨i,hi,?_,xi⟩
    intro io
    have xy := (rc_add_zero w io).mp xi
    have ac := am_congr w xx yy xy xy
    have ns := (an_group w).single ((ag_rows w ac am_refl am_refl).mp ae) ce
    have nq : ¬ SameRow Q q o := fun qo => roc_live w (count_mul w hx hx xx) ae
      ((am_zero w pq).mpr (.inr qo))
    exact rp (am_rev ((am_cancel w nq (aq_comm w pq (cd_axis w hq))
      (aq_comm w rq (cd_axis w hq))).mpr ns))
  exact .inr yx

/-- Remove two rows and order their inputs with a third that remains. -/
theorem op_spacing_three_exists {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S t v)
    (dt : Smaller Q e o d t) (all : ∀ p, S p → OPNestRead Q e o d b p q) :
    ∃ x n y s z u, OPSpacingAt Q e o d b S x n ∧ OPSpacingAt Q e o d b S y s ∧
      OPSpacingAt Q e o d b S z u ∧ Smaller Q e o x y ∧ Smaller Q e o y z := by
  have one := count_one w
  have nt : ¬ SameRow Q t o := fun eq => read_no_back w dt
    ⟨d,rc_succ one two,an_swap w ((rc_add_zero w eq).mpr am_refl)⟩
  obtain ⟨p,sp⟩ := op_crowd_row prod nt
  obtain ⟨hp,hq,x,a,n,hx,bx,dx,xp,xx,ae,pq⟩ := all p sp
  obtain ⟨A,i,_,drop,rest,it,_⟩ := op_row_strip w prod sp hp.1
  have ni : ¬ SameRow Q i o := fun eq => read_no_back w dt
    ⟨e,one,(ag_rows w ((rc_add_zero w eq).mp (an_swap w it)) am_refl am_refl).mp two⟩
  obtain ⟨r,ar⟩ := op_crowd_row rest ni
  obtain ⟨sr,rp⟩ := (drop r).mp ar
  obtain ⟨hr,_,y,c,s,hy,by',dy,yr,yy,ce,rq⟩ := all r sr
  obtain ⟨B,j,_,erase,last,ji,_⟩ := op_row_strip w rest ar hr.1
  have nj : ¬ SameRow Q j o := fun eq => read_no_back w dt
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_rev ((rc_add_zero w eq).mp (an_swap w (az_rotate w ji two it))))⟩
  obtain ⟨l,bl⟩ := op_crowd_row last nj
  obtain ⟨al,lr⟩ := (erase l).mp bl
  obtain ⟨sl,lp⟩ := (drop l).mp al
  obtain ⟨_,_,z,g,u,hz,bz,dz,zl,zz,ge,lq⟩ := all l sl
  have X' : OPSpacingAt Q e o d b S x n := ⟨hx,bx,dx,a,p,xx,ae,sp,xp,q,hq,pq⟩
  have Y : OPSpacingAt Q e o d b S y s := ⟨hy,by',dy,c,r,yy,ce,sr,yr,q,hq,rq⟩
  have Z : OPSpacingAt Q e o d b S z u := ⟨hz,bz,dz,g,l,zz,ge,sl,zl,q,hq,lq⟩
  have xz := op_spacing_compare w hq hx xx ae pq hz zz ge lq lp
  have yz := op_spacing_compare w hq hy yy ce rq hz zz ge lq lr
  rcases op_spacing_compare w hq hx xx ae pq hy yy ce rq rp with xy|yx
  · rcases yz with yz|zy
    · exact ⟨x,n,y,s,z,u,X',Y,Z,xy,yz⟩
    rcases xz with xz|zx
    · exact ⟨x,n,z,u,y,s,X',Z,Y,xz,zy⟩
    exact ⟨z,u,x,n,y,s,Z,X',Y,zx,xy⟩
  rcases xz with xz|zx
  · exact ⟨y,s,x,n,z,u,Y,X',Z,yx,xz⟩
  rcases yz with yz|zy
  · exact ⟨y,s,z,u,x,n,Y,Z,X',yz,zx⟩
  exact ⟨z,u,y,s,x,n,Z,Y,X',zy,yx⟩

#print axioms op_spacing_compare
#print axioms op_spacing_three_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
