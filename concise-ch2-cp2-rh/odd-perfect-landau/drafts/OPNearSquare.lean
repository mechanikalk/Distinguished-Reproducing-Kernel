import OPNearReflect

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- If B + g = m and B² ≤ U, then m² ≤ U + 2gm.
    The two extra products are gB and gm, with gB ≤ gm. -/
theorem op_near_loss {B U V : X} (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (hg : rc_count Q e o g) (bg : IntrinsicSum Q B g m)
    (bb : am_mul Q e o B B V) (gm : am_mul Q e o g m h)
    (mm : am_mul Q e o m m b) (hh : IntrinsicSum Q h h a)
    (vu : Within Q e o V U) (ua : IntrinsicSum Q U a z) : Within Q e o b z := by
  obtain ⟨p,_,gb⟩ := cd_mul w hg hB
  obtain ⟨q,_,bm⟩ := cd_mul w hB (count_add w hB hg bg)
  have vp := ag_distrib w bg bb (aq_comm w gb (cd_axis w hB)) bm
  have qh := ad_right w (an_group w) bg bm gm mm
  have ph := op_within_mul w hg ⟨g,hg,bg⟩ gb gm
  obtain ⟨r,pr⟩ := (an_group w).reversible.toProbeSum.total p h
  have ra := (op_shift w (an_swap w pr) (an_swap w hh)).mpr ph
  exact op_limit_add w vu ra (az_rotate w vp pr qh) ua

/-- At B = 2y + s, where s + g = y and 6g + 9 ≤ y,
    the square B² exceeds eight times the norm y² + 1. -/
theorem op_near_square {B E U V H J A T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hy : rc_count Q e o y) (hs : rc_count Q e o s) (hg : rc_count Q e o g)
    (sg : IntrinsicSum Q s g y) (dy : am_mul Q e o d y v) (vs : IntrinsicSum Q v s B)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (dl : am_mul Q e o d l E) (en : am_mul Q e o E n U) (bb : am_mul Q e o B B V)
    (ey : Within Q e o e y) (tg : am_mul Q e o t g H) (hh : IntrinsicSum Q H H J)
    (tt : am_mul Q e o t t A) (ja : IntrinsicSum Q J A T) (ty : Within Q e o T y) :
    Smaller Q e o U V := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hE := count_mul w hd (rc_succ ht four) dl
  have hB := count_add w (count_mul w hd hy dy) hs vs
  have hc := count_mul w hy hy yy
  have hH := count_mul w ht hg tg
  have hJ := count_add w hH hH hh
  have hA := count_mul w ht ht tt
  have plus := (an_group w).reversible.toProbeSum.total
  have ea := op_nona_eight w two three four tt dl
  obtain ⟨a,_,jy⟩ := cd_mul w hJ hy
  obtain ⟨i,_,ay⟩ := cd_mul w hA hy
  obtain ⟨j,_,Ty⟩ := cd_mul w (count_add w hJ hA ja) hy
  obtain ⟨k,ak⟩ := plus a A
  have ai := op_within_mul w hA ey (am_one_right w (cd_axis w hA)) ay
  have kj := (op_shift w ak (ad_right w (an_group w) ja jy ay Ty)).mpr ai
  have kc := within_trans w kj (op_within_mul w hy ty (aq_comm w Ty (cd_axis w hy)) yy)
  apply (op_bound w (count_mul w hB hB bb) (count_mul w hE (rc_succ hc ce) en)).resolve_left
  intro vu
  obtain ⟨m,hm,tm⟩ := cd_mul w ht hy
  have bg := bezout_translate w sg vs (ad_right w (an_group w) three dy am_one_left tm)
  obtain ⟨h,_,Hy⟩ := cd_mul w hH hy
  have gm := op_reassociate w (aq_comm w tg (cd_axis w hg)) tm Hy
  obtain ⟨b,_,mm⟩ := cd_mul w hm hm
  obtain ⟨z,ua⟩ := plus U a
  have bz := op_near_loss w hB hg bg bb gm mm (ad_right w (an_group w) hh Hy Hy jy) vu ua
  obtain ⟨u,_,ec⟩ := cd_mul w hE hc
  have uc := ad_right w (an_group w) ea ec am_one_left (aq_quad w tm tm tt yy mm)
  have ue := ag_distrib w ce ec (am_one_right w (cd_axis w hE)) en
  obtain ⟨r,ar⟩ := plus a E
  have cr := (op_shift w uc (az_rotate w ue (an_swap w ar) ua)).mp bz
  exact read_no_back w ⟨e,one,am_one_live w,bezout_translate w ea ar ak⟩ (within_trans w kc cr)

#print axioms op_near_loss
#print axioms op_near_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
