import OPCloseResidue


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


/-- At a short step, record the gap r=p−y and its quotient k.
    Keeping the mark on the input will make both numbers unique. -/
def OPCloseAt (Q : X → X → Prop) (e o F y p r k : X) : Prop :=
  CountPrime Q e o p ∧ (¬ CountDvd Q e o F p) ∧
    rc_count Q e o r ∧ (¬ SameRow Q r o) ∧ IntrinsicSum Q y r p ∧ rc_count Q e o k ∧
    (∃ c b, am_mul Q e o y y c ∧ IntrinsicSum Q c e b ∧ CountDvd Q e o p b) ∧
    ∃ a n, am_mul Q e o r r a ∧ IntrinsicSum Q a e n ∧ am_mul Q e o p k n

/-- Five cannot mark the later point either. Its only even
    root below five is two, already the first positive even count. -/
theorem op_close_last {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (ny : ¬ SameRow Q y o) (dy : CountDvd Q e o d y)
    (yx : Smaller Q e o y x) (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hp : CountPrime Q e o p) (xp : Smaller Q e o x p) (pb : CountDvd Q e o p b) :
    ¬ CountDvd Q e o F p := by
  intro fp
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hf := op_five_prime w two three four five
  have pf := (hs_row_cases w p F).resolve_right fun ne => op_distinct_free w hp hf ne fp
  have lp : IntrinsicSum Q l e p := (ag_rows w am_refl am_refl pf).mpr five
  have dp : Smaller Q e o d p :=
    ⟨t,ht,roc_live w hd three,az_rotate w (az_rotate w three two four) three lp⟩
  have odd : ¬ CountDvd Q e o d p := fun hit =>
    am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      ((op_column_omit w hx dx xx ae).1 d hd (cd_self w hd) (cd_trans w hit pb)))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,only⟩ := op_single_root w two hp odd ⟨x,a,b,hx,xx,ae,pb⟩
  have xd := am_trans (only x a b hx dx xp xx ae pb)
    (am_rev (only d l p hd (cd_self w hd) dp (op_four w two three four) lp (cd_self w hp.1)))
  exact read_no_back w yx (within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xd⟩
    (divisor_within w hd ny dy))

/-- A step with x at most three times y reflects y in its mark.
    The two gaps have the same quotient and differ by it. -/
theorem op_close_read {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (edge : OPShiftEdge Q e o d y x) (ty : am_mul Q e o t y v) (xv : Within Q e o x v) :
    ∃ p r k L s a b, OPCloseAt Q e o F y p r k ∧ OPCloseAt Q e o F x L s k ∧
      IntrinsicSum Q p r x ∧ IntrinsicSum Q r k s ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ am_mul Q e o p L b := by
  obtain ⟨hy,dy,yx,⟨hx,dx,A,B,L,xa,eb,hL,xL,lb⟩,c,n,a,b,p,yy,ce,xx,ae,hp,pn,pb,first⟩ := edge
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have same := law.single ((ag_rows w (am_congr w xa xx am_refl am_refl) am_refl am_refl).mp eb) ae
  have Lb := cd_move w lb am_refl same
  obtain ⟨ny,yp,_,_⟩ := op_first_gcd w two (rc_succ (count_mul w hx hx xx) ae)
    hy dy yy ce hp pb pn first
  have odd : ¬ CountDvd Q e o d p := fun hit =>
    am_one_live w (rc_injective w two (law.reversible.toProbeSum.zero (ra_origin w) e).1
      ((op_column_omit w hy dy yy ce).1 d hd (cd_self w hd) (cd_trans w hit pn)))
  obtain ⟨m,pp⟩ := plus p p
  have yx' := op_close_sum w two three hp odd hy dy yp yy ce pn hx dx yx xx ae pb ty xv pp
  have fp := op_close_five w two three four five hp hy dy yp yy ce pn pp yx' ty xv
  have fl := op_close_last w two three four five ny dy yx hx dx xx ae hL xL Lb
  have pl := op_close_factor w two three hp hy yp hx dx yx xx ae pb ty xv pp yx' hL xL Lb
  obtain ⟨r,hr,nr,yr⟩ := yp
  obtain ⟨X',px⟩ := plus r p
  have pr := (ag_rows w am_refl am_refl (law.cancel (az_rotate w yr px pp) yx' am_refl)).mp
    (an_swap w px)
  obtain ⟨R,_,rr⟩ := cd_mul w hr hr
  obtain ⟨j,re⟩ := plus R e
  obtain ⟨k,hk,pk⟩ := op_mirror w hp.1 hy hr yr yy ce rr re pn
  obtain ⟨s,rs⟩ := plus r k
  have ns : ¬ SameRow Q s o := fun so => nr (ro_proper w (roc_nonnegative w hr)
    (roc_nonnegative w hk) ((ag_rows w am_refl am_refl so).mp rs)).1
  obtain ⟨xs,next⟩ := op_close_step w hp hr pr hk rr re pk xx ae pl rs
  exact ⟨p,r,k,L,s,a,b,⟨hp,fp,hr,nr,yr,hk,⟨c,n,yy,ce,pn⟩,R,j,rr,re,pk⟩,
    ⟨hL,fl,count_add w hr hk rs,ns,xs,hk,⟨a,b,xx,ae,Lb⟩,next⟩,pr,rs,xx,ae,pl⟩

#print axioms OPCloseAt
#print axioms op_close_last
#print axioms op_close_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
