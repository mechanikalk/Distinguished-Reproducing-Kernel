import BNReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d j k n p q t x A B E F G H J L R T Z : X}

/-- At the opposite of d, the cubic gap factors as R times
    x(x−d)+d². No division by R is needed. -/
theorem bw_factor (w : rw_marked Q e o f M D P)
    (cube : hs_cube Q e o d c) (xr : IntrinsicSum Q x d R)
    (xc : hs_cube Q e o x Z) (zc : IntrinsicSum Q Z c B) :
    ∃ p t b a, IntrinsicSum Q d p x ∧ am_mul Q e o x p t ∧ am_mul Q e o d d b ∧
      IntrinsicSum Q t b a ∧ am_mul Q e o R a B := by
  have grp := an_group w
  obtain ⟨b,dd,db⟩ := cube
  obtain ⟨_,xx,_⟩ := id xc
  have ax := ad_axis w xx
  have ad := ad_axis w dd
  obtain ⟨W,dW⟩ := grp.reversible.onto d o
  obtain ⟨p,dp⟩ := grp.reversible.onto d x
  obtain ⟨t,xp,_⟩ := am_total w ax p
  obtain ⟨a,tb⟩ := grp.reversible.toProbeSum.total t b
  obtain ⟨C,Wb,_⟩ := am_total w (az_diff_axis w ad (am_null w) dW) b
  have ww := bs_neg_sq w dd dW
  have neg := ad_right w grp (an_swap w dW) Wb db am_zero_left
  have form : BNForm Q e o x W a := ⟨p,t,b,ro_back w (an_swap w dp) dW,xp,ww,tb⟩
  obtain ⟨_,Ra,_⟩ := am_total w (an_sum_axis w ax ad xr) a
  have gap := bn_change w ⟨b,ww,Wb⟩ xc (an_swap w (ro_back w xr dW)) (bn_flip w form) Ra
  exact ⟨p,t,b,a,dp,xp,dd,tb,am_move w Ra am_refl am_refl
    (grp.single (ro_back w (an_swap w gap) neg) zc)⟩

/-- The row m=2x−d satisfies m+3d=2R. The square gap from d
    to m is 4x(x−d), so adding 3d² gives four times the form. -/
theorem bw_center (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qd : am_mul Q e o q d A)
    (Ad : am_mul Q e o A d J) (xr : IntrinsicSum Q x d R)
    (dp : IntrinsicSum Q d p x) (xp : am_mul Q e o x p t)
    (dd : am_mul Q e o d d b) (tb : IntrinsicSum Q t b a) :
    ∃ m u r v, IntrinsicSum Q R R r ∧ IntrinsicSum Q m A r ∧
      am_mul Q e o m m u ∧ am_mul Q e o j a v ∧ IntrinsicSum Q u J v := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have ax := ad_axis w xp
  have ap := az_diff_axis w (ad_axis w dd) ax dp
  have aj := am_closed w nn (ad_axis w nn)
  obtain ⟨m,xp'⟩ := plus x p
  obtain ⟨u,mm,_⟩ := am_total w (an_sum_axis w ax ap xp') m
  obtain ⟨r,RR⟩ := plus R R
  obtain ⟨_,xx⟩ := plus x x
  obtain ⟨_,pp⟩ := plus p p
  obtain ⟨_,nd,_⟩ := am_total w (ad_axis w nn) d
  have dD := ad_right w grp en am_one_left nd qd
  have md := defect_assoc w xp' (an_swap w dp) xx
  have mA := az_rotate w md dD (bp_grid w xr xr RR xx ((ri_double w two).mp nd))
  obtain ⟨_,jt,_⟩ := am_total w aj t
  obtain ⟨_,jb,_⟩ := am_total w aj b
  obtain ⟨v,ja,_⟩ := am_total w aj a
  have prod := aq_quad w nn (aq_comm w xp ap) ((ri_double w two).mpr pp)
    ((ri_double w two).mpr xx) jt
  have gap := bp_square_gap w dd mm (an_swap w md) (az_rotate w dp pp xp') prod
  have qe := (rc_add_step w two (an_swap w en)).mp ((ri_double w two).mp nn)
  have bJ := ad_right w grp (an_swap w qe) am_one_left (bhc_assoc w qd dd Ad) jb
  exact ⟨m,u,r,v,RR,mA,mm,ja,defect_assoc w (an_swap w gap) bJ (ag_distrib w tb jt jb ja)⟩

/-- At T=4R the second discriminant is sixteen times the form
    and its product with T is 64(x³+c), even at R=0. -/
theorem bw_measure (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (cube : hs_cube Q e o d c) (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (xr : IntrinsicSum Q x d R) (jr : am_mul Q e o j R T)
    (xc : hs_cube Q e o x Z) (zc : IntrinsicSum Q Z c B)
    (kk : am_mul Q e o k k L) (lb : am_mul Q e o L B G) :
    ∃ S N, IntrinsicSum Q T E S ∧ BZDelta Q e o F S N ∧ am_mul Q e o T N G := by
  obtain ⟨p,t,b,a,dp,xp,dd,tb,Ra⟩ := bw_factor w cube xr xc zc
  obtain ⟨m,u,r,v,RR,mA,mm,ja,uJ⟩ := bw_center w two en nn qd Ad xr dp xp dd tb
  have an' := ad_axis w nn
  have aj := ad_axis w jr
  obtain ⟨S,nm,_⟩ := am_total w an' m
  have rr := (ri_double w two).mp (bhc_assoc w nn ((ri_double w two).mpr RR) jr)
  have te := ro_back w (bp_grid w mA mA rr ((ri_double w two).mp nm) aa) he
  obtain ⟨i,nF,_⟩ := am_total w an' F
  obtain ⟨l,ni,_⟩ := am_total w an' i
  obtain ⟨z,ju,_⟩ := am_total w aj u
  obtain ⟨N,jv,_⟩ := am_total w aj v
  have lN := ag_distrib w (an_swap w (ro_back w uJ jf)) (am_compose w nn nF ni) jv ju
  have delta : BZDelta Q e o F S N :=
    ⟨z,i,l,aq_quad w nn mm nm nm ju,(ri_double w two).mp nF,(ri_double w two).mp ni,lN⟩
  obtain ⟨_,jj,_⟩ := am_total w aj j
  have scale := aq_comm w (aq_quad w jn jn jj nn kk) aj
  exact ⟨S,N,te,delta,aq_quad w scale Ra jr (am_compose w jj ja jv) lb⟩

#print axioms bw_factor
#print axioms bw_center
#print axioms bw_measure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
