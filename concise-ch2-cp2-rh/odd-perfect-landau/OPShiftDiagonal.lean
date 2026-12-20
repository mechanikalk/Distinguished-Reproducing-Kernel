import OPCycleBound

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

/-- In z²+1 = u²+v², a second coordinate above the unit
    puts the first coordinate strictly below z. -/
theorem op_diagonal_leg (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (zz : am_mul Q e o z z a) (ae : IntrinsicSum Q a e t)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (ev : Smaller Q e o e v)
    (uu : am_mul Q e o u u b) (vv : am_mul Q e o v v c) (bc : IntrinsicSum Q b c t) :
    Smaller Q e o u z := by
  apply (op_bound w hz hu).resolve_left
  intro zu
  obtain ⟨p,_,zp⟩ := cd_mul w hz hu
  obtain ⟨k,hk,ak⟩ := within_trans w (op_within_mul w hz zu zz zp)
    (op_within_mul w hu zu (aq_comm w zp (cd_axis w hu)) uu)
  obtain ⟨r,kc⟩ := (an_group w).reversible.toProbeSum.total k c
  have re := (an_group w).cancel (az_rotate w ak kc bc) ae am_refl
  exact read_no_back w ev (within_trans w (count_square_bound w hv vv)
    ⟨k,hk,(ag_rows w am_refl am_refl re).mp (an_swap w kc)⟩)

/-- With h = zv the two complementary factors satisfy
    t + (h-u)(h+u) = tv². -/
theorem op_diagonal_product (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (zz : am_mul Q e o z z a) (ae : IntrinsicSum Q a e t)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (uu : am_mul Q e o u u b) (vv : am_mul Q e o v v c) (bc : IntrinsicSum Q b c t)
    (zh : am_mul Q e o z v h) (hi : rc_count Q e o i)
    (ui : IntrinsicSum Q u i h) (uh : IntrinsicSum Q u h j) (ij : am_mul Q e o i j k) :
    CountDvd Q e o t k := by
  have law := an_group w
  have ha := count_mul w hz hz zz
  have hc := count_mul w hv hv vv
  have ht := rc_succ ha ae
  have hh := count_mul w hz hv zh
  obtain ⟨p,_,up⟩ := cd_mul w hu hh
  obtain ⟨q,_,uq⟩ := cd_mul w hu hi
  obtain ⟨r,_,hr⟩ := cd_mul w hh hi
  obtain ⟨l,_,ac⟩ := cd_mul w ha hc
  obtain ⟨m,_,tc⟩ := cd_mul w ht hc
  have hl := aq_quad w zz vv zh zh ac
  have bq := ag_distrib w ui uu uq up
  have pr := ag_distrib w ui (aq_comm w up (cd_axis w hh)) hr hl
  have qr := ad_right w law uh uq hr (aq_comm w ij (cd_axis w (count_add w hu hh uh)))
  have bk := az_rotate w bq qr pr
  have lc := ad_right w law ae ac am_one_left tc
  have tk := bezout_translate w bk (an_swap w bc) (an_swap w lc)
  exact cd_diff w ht (count_mul w hi (count_add w hu hh uh) ij)
    (cd_self w ht) ⟨c,hc,tc⟩ tk

/-- A second pair of coordinates above the unit rules out an
    immediate image. Both factors zv-u and zv+u lie strictly
    between the blank row and the common norm. -/
theorem op_diagonal (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (zz : am_mul Q e o z z a) (ae : IntrinsicSum Q a e t)
    (hu : rc_count Q e o u) (eu : Smaller Q e o e u)
    (hv : rc_count Q e o v) (ev : Smaller Q e o e v)
    (uu : am_mul Q e o u u b) (vv : am_mul Q e o v v c) (bc : IntrinsicSum Q b c t) :
    ¬ CountCover Q e o t := by
  intro cover
  have ha := count_mul w hz hz zz
  have ht := rc_succ ha ae
  have at' : Smaller Q e o a t := ⟨e,count_one w,am_one_live w,ae⟩
  have uz := op_diagonal_leg w hz zz ae hu hv ev uu vv bc
  obtain ⟨d,hd,nd,vd⟩ := op_diagonal_leg w hz zz ae hv hu eu vv uu (an_swap w bc)
  obtain ⟨g,hg,ge⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨h,hh,zh⟩ := cd_mul w hz hv
  obtain ⟨p,hp,_,ep⟩ := ev
  have zh' := op_within_mul w hz (show Within Q e o e v from ⟨p,hp,ep⟩)
    (am_one_right w (cd_axis w hz)) zh
  obtain ⟨i,hi,ni,ui⟩ := (op_bound w hh hu).resolve_left
    (fun hu' => read_no_back w uz (within_trans w zh' hu'))
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,uh⟩ := plus u h
  have hj := count_add w hu hh uh
  have nh : ¬ SameRow Q h o := fun ho => ni (ro_proper w (roc_nonnegative w hu)
    (roc_nonnegative w hi) ((ag_rows w am_refl am_refl ho).mp ui)).2
  have nj : ¬ SameRow Q j o := fun jo => nh (ro_proper w (roc_nonnegative w hu)
    (roc_nonnegative w hh) ((ag_rows w am_refl am_refl jo).mp uh)).2
  obtain ⟨m,ve⟩ := plus v e
  have mz : Within Q e o m z := ⟨g,hg,bezout_translate w (an_swap w ge) ve vd⟩
  obtain ⟨n,_,zm⟩ := cd_mul w hz (rc_succ hv ve)
  have hz' := ag_distrib w ve zh (am_one_right w (cd_axis w hz)) zm
  obtain ⟨r,hr,_,ur⟩ := uz
  have jn := (op_shift w (an_swap w uh) hz').mpr (show Within Q e o u z from ⟨r,hr,ur⟩)
  have ja := within_trans w jn (op_within_mul w hz mz zm zz)
  have ih : Within Q e o i h := ⟨u,hu,an_swap w ui⟩
  have ij' := within_trans w ih (show Within Q e o h j from ⟨u,hu,an_swap w uh⟩)
  have miss : ¬ CountDvd Q e o t i := fun ti =>
    read_no_back w at' (within_trans w (divisor_within w ht ni ti) (within_trans w ij' ja))
  obtain ⟨k,_,ij⟩ := cd_mul w hi hj
  have tk := op_diagonal_product w hz zz ae hu hv uu vv bc zh hi ui uh ij
  have tj := op_image_cancel w ht cover hi miss ij hj tk
  exact read_no_back w at' (within_trans w (divisor_within w ht nj tj) ja)

/-- The quotient in the shift y = x + (x²+1)l has coordinates
    xl+1 and l. The proof uses only the sum and product readings. -/
theorem op_shift_coordinates (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (hl : rc_count Q e o l) (pl : am_mul Q e o p l h) (xh : IntrinsicSum Q x h y)
    (xy : IntrinsicSum Q x y c) (lc : am_mul Q e o l c v) (ve : IntrinsicSum Q v e t)
    (xl : am_mul Q e o x l k) (ke : IntrinsicSum Q k e u)
    (uu : am_mul Q e o u u b) (ll : am_mul Q e o l l d) : IntrinsicSum Q b d t := by
  have law := an_group w
  have hk := count_mul w hx hl xl
  have hu := rc_succ hk ke
  have hd := count_mul w hl hl ll
  have hp := rc_succ (count_mul w hx hx xx) ae
  obtain ⟨g,_,ad⟩ := cd_mul w (count_mul w hx hx xx) hd
  obtain ⟨i,_,pd⟩ := cd_mul w hp hd
  obtain ⟨j,_,ku⟩ := cd_mul w hk hu
  obtain ⟨m,_,ly⟩ := cd_mul w hl (count_add w hx (count_mul w hp hl pl) xh)
  have kk := aq_quad w xx ll xl xl ad
  have gd := ad_right w law ae ad am_one_left pd
  have lh := aq_comm w (am_compose w pl ll pd) (cd_axis w hl)
  have km := ag_distrib w xh (aq_comm w xl (cd_axis w hl)) lh ly
  have kv := ag_distrib w xy (aq_comm w xl (cd_axis w hl)) ly lc
  have gk := ag_distrib w ke kk (am_one_right w (cd_axis w hk)) ku
  have ju := ad_right w law ke ku am_one_left uu
  have jd := bezout_translate w gd (an_swap w gk) km
  have mu := az_rotate w (an_swap w kv) ke ve
  exact an_swap w (az_rotate w (an_swap w jd) ju mu)

/-- At positive x and l above the unit, an immediate shifted
    quotient cannot be the whole norm on the unit column. -/
theorem op_shift_diagonal (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (hl : rc_count Q e o l) (el : Smaller Q e o e l)
    (pl : am_mul Q e o p l h) (xh : IntrinsicSum Q x h y)
    (xy : IntrinsicSum Q x y c) (lc : am_mul Q e o l c v) (ve : IntrinsicSum Q v e t)
    (hz : rc_count Q e o z) (zz : am_mul Q e o z z g) (ge : IntrinsicSum Q g e t) :
    ¬ CountCover Q e o t := by
  obtain ⟨r,hr,_,er⟩ := id el
  have nl : ¬ SameRow Q l o := fun lo => am_one_live w (ro_proper w (roc_nonnegative w (count_one w))
    (roc_nonnegative w hr) ((ag_rows w am_refl am_refl lo).mp er)).1
  obtain ⟨k,hk,xl⟩ := cd_mul w hx hl
  obtain ⟨u,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  have hu := rc_succ hk ke
  obtain ⟨b,_,uu⟩ := cd_mul w hu hu
  obtain ⟨d,_,ll⟩ := cd_mul w hl hl
  have bd := op_shift_coordinates w hx xx ae hl pl xh xy lc ve xl ke uu ll
  exact op_diagonal w hz zz ge hu ⟨k,hk,aq_live w xl nx nl,an_swap w ke⟩ hl el uu ll bd

#print axioms op_diagonal_leg
#print axioms op_diagonal_product
#print axioms op_diagonal
#print axioms op_shift_coordinates
#print axioms op_shift_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
