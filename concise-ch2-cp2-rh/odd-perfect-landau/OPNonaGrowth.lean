import OPNonaGrowthLength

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

/-- Squaring 4c ≤ 2^j twice gives (4c)⁴ ≤ 2^(2L).
    With k = r + 3 the extra exponent gap gives 2^(2L) < 8^r ≤ p^r.
    Restoring p³ bounds the product (4pc)³(4c). -/
theorem op_nona_growth {F E N L V W : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (gg : am_mul Q e o F F g) (dl : am_mul Q e o d l E) (tt : am_mul Q e o t t N)
    (hp : rc_count Q e o p) (ep : Within Q e o E p)
    (pow : rpow_at Q e o p k a) (ke : IntrinsicSum Q k e L)
    (jj : IntrinsicSum Q j j L) (big : Within Q e o g j)
    (hc : rc_count Q e o c) (bound : Within Q e o c n)
    (nl : am_mul Q e o N L m) (square : am_mul Q e o m m n)
    (ec : am_mul Q e o l c u) (pu : am_mul Q e o p u v)
    (vv : am_mul Q e o v v V) (v2v : am_mul Q e o V v W) (v3u : am_mul Q e o W u z) :
    Smaller Q e o z a := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hu := count_mul w hl hc ec
  have hE := count_mul w hd hl dl
  have np : ¬ SameRow Q p o := by
    obtain ⟨i,hi,ei⟩ := ep
    exact fun po => aq_live w dl (roc_live w one two) (roc_live w ht four)
      (ro_proper w (roc_nonnegative w hE) (roc_nonnegative w hi) ((ag_rows w am_refl am_refl po).mp ei)).1
  obtain ⟨y,hy,dy,uy⟩ := op_nona_growth_half w two three four five gg dl tt jj big hc bound nl square ec
  obtain ⟨x,ll⟩ := (an_group w).reversible.toProbeSum.total L L
  obtain ⟨r,b,hr,rt,tr,xb⟩ := op_nona_growth_length w two three four five gg (rpow_count pow) ke jj big ll
  obtain ⟨Y,hY,yy⟩ := cd_mul w hy hy
  obtain ⟨B,hB,YY⟩ := cd_mul w hY hY
  have dL := rpow_add w dy dy jj yy
  have dx := rpow_add w dL dL ll YY
  have dt := rpow_succ (rpow_succ (rpow_one w (cd_axis w hd)) two (op_four w two three four)) three dl
  obtain ⟨H,_,eh,_⟩ := rpow_total w (cd_axis w hE) hr
  obtain ⟨A,_,pa,_⟩ := rpow_total w (cd_axis w hp) hr
  have bh := op_pow_rise w hd (show Smaller Q e o e d from ⟨e,one,am_one_live w,two⟩)
    dx (op_iterated_power w dt eh tr) xb
  have ha := op_pow_base w hE eh pa ep
  have ba := (op_bound w (op_period_power_count w hp pa) hB).resolve_left
    (fun ab => read_no_back w bh (within_trans w ha ab))
  obtain ⟨U,hU,uu⟩ := cd_mul w hu hu
  obtain ⟨R,hR,UU⟩ := cd_mul w hU hU
  have uy' := op_mul_limits w hy hu uy uy uu yy
  have rb := op_mul_limits w hY hU uy' uy' UU YY
  have ra := op_limit_strict w hR (op_period_power_count w hp pa) rb ba
  obtain ⟨I,hI,pp⟩ := cd_mul w hp hp
  obtain ⟨J,hJ,pi⟩ := cd_mul w hp hI
  have pj := rpow_succ (rpow_succ (rpow_one w (cd_axis w hp)) two pp) three pi
  have ja := (rpow_add_iff w pj pa (an_swap w rt)).mp pow
  obtain ⟨K,_,ku⟩ := cd_mul w hU hu
  have iv := aq_quad w pu pu pp uu vv
  have jw := aq_quad w iv pu (aq_comm w pi (cd_axis w hI)) ku v2v
  have jr := op_reassociate w jw (am_compose w ku uu UU) v3u
  exact op_growth_three_scale w hJ (op_pow_live w np pj) ra jr ja

#print axioms op_nona_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
