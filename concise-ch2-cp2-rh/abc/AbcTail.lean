import AbcPoint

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

theorem abc_order (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) :
    Within Q e o a b ∨ Smaller Q e o b a := by
  rcases rc_distance w ha hb with ⟨g,hg,ag|bg⟩
  · exact .inl ⟨g,hg,ag⟩
  rcases hs_row_cases w g o with go|ng
  · exact .inl ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ((rc_add_zero w go).mp bg))⟩
  exact .inr ⟨g,hg,ng,bg⟩

theorem abc_within_self (w : rw_marked Q e o f M D P) (x : X) : Within Q e o x x :=
  ⟨o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).2⟩

theorem abc_power_live (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (ax : rpow_at Q e o a k x) :
    ¬ SameRow Q x o := by
  obtain ⟨_,_,_,nz,uniq⟩ := abc_power w ha na (rpow_count ax)
  exact fun xo => nz (am_trans (uniq x ax) xo)

/-- Both c and x are larger than their respective competitors.
    Then c times x² exceeds d times y². -/
theorem abc_square_excludes (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (dc : Smaller Q e o d c) (yx : Smaller Q e o y x)
    (xx : am_mul Q e o x x u) (yy : am_mul Q e o y y v)
    (cu : am_mul Q e o c u s) (dv : am_mul Q e o d v t)
    (hy : rc_count Q e o y) (st : Within Q e o s t) : False := by
  obtain ⟨i,hi,_,yi⟩ := yx
  have le : Within Q e o y x := ⟨i,hi,yi⟩
  have vu := abc_mul_mono w hy hx le le yy xx
  have hu := count_mul w hx hx xx
  obtain ⟨z,_,du⟩ := cd_mul w hd hu
  have tz := abc_mul_mono w hd hu (abc_within_self w d) vu dv du
  obtain ⟨j,hj,nj,dj⟩ := dc
  obtain ⟨m,hm,ju⟩ := cd_mul w hj hu
  have zs : Smaller Q e o z s :=
    ⟨m,hm,aq_live w ju nj (aq_live w xx nx nx),ad_right w (an_group w) dj du ju cu⟩
  exact read_no_back w zs (within_trans w st tz)

/-- At exponent k, every exception has height bounded by the
    multiplier for exponent 2k+1. All operations are on count rows. -/
theorem abc_uniform_tail (w : rw_marked Q e o f M D P) (bound : AbcUniform Q e o) :
    AbcTail Q e o := by
  intro k hk _
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,kk⟩ := plus k k
  obtain ⟨j,ij⟩ := plus i e
  obtain ⟨d,hd,nd,all⟩ := bound j (rc_succ (count_add w hk hk kk) ij)
    (roc_live w (count_add w hk hk kk) ij)
  refine ⟨d,hd,nd,?_⟩
  intro a b c n r l x y point kl ck rl yx
  obtain ⟨hc,nc,_,_,hr,_,_⟩ := abc_positive w point
  rcases abc_order w hc hd with cd|dc
  · exact cd
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rl
  obtain ⟨u,hu,xx⟩ := cd_mul w hx hx
  obtain ⟨v,hv,yy⟩ := cd_mul w hy hy
  obtain ⟨s,_,cu⟩ := cd_mul w hc hu
  obtain ⟨t,_,dv⟩ := cd_mul w hd hv
  obtain ⟨m,ll⟩ := plus l l
  have lk := an_swap w ((rc_add_step w kl kk).mpr ij)
  have jm := (rc_add_step w kl lk).mp ll
  have cs := rpow_succ (rpow_add w ck ck kk xx) ij cu
  have rv := rpow_add w rl rl ll yy
  have st := all a b c n r s v t point ⟨cs,⟨m,jm,rv⟩,dv⟩
  exact (abc_square_excludes w hd hx (abc_power_live w hc nc ck) dc yx xx yy cu dv hy st).elim

/-- Conversely, a threshold h for this exponent supplies the
    multiplier h^k, including the heights at or below h. -/
theorem abc_tail_uniform (w : rw_marked Q e o f M D P) (tail : AbcTail Q e o) :
    AbcUniform Q e o := by
  intro k hk nk
  obtain ⟨h,hh,nh,test⟩ := tail k hk nk
  obtain ⟨d,hdp,hd,nd,_⟩ := abc_power w hh nh hk
  refine ⟨d,hd,nd,?_⟩
  rintro a b c n r x y z point ⟨ck,⟨l,kl,rl⟩,dy⟩
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rl
  have nz := aq_live w dy nd (abc_power_live w hr nr rl)
  rcases abc_order w hx hy with xy|yx
  · exact within_trans w xy (divisor_within w hy nz ⟨d,hd,aq_comm w dy (cd_axis w hy)⟩)
  have ch := test a b c n r l x y point kl ck rl yx
  exact within_trans w (abc_power_mono w hc hh ch ck hdp)
    (divisor_within w hd nz ⟨y,hy,dy⟩)

theorem abc_tail_iff (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcTail Q e o :=
  ⟨abc_uniform_tail w,abc_tail_uniform w⟩

#print axioms abc_order
#print axioms abc_within_self
#print axioms abc_power_live
#print axioms abc_square_excludes
#print axioms abc_uniform_tail
#print axioms abc_tail_uniform
#print axioms abc_tail_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
