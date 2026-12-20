import AbcSmooth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n r s d m k l h j x y t u : X}

/-- Raising the label comparison to 2d gives
    (j^d)² s^l < c^l ≤ hs s^l. Since h < s, the label power cannot exceed s. -/
theorem abc_smooth_lift (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (rs : CountDvd Q e o r s)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dd : IntrinsicSum Q d d m) (km : am_mul Q e o k m l)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (hs' : Smaller Q e o h s)
    (est : AbcEstimate Q e o c r l h)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (ck : rpow_at Q e o c k x) (sk : rpow_at Q e o s k y)
    (jy : am_mul Q e o j y t) (tx : Smaller Q e o t x)
    (jd : rpow_at Q e o j d u) : Within Q e o u s := by
  obtain ⟨hc,nc,_,_,hr,_⟩ := abc_positive w point
  have bound := abc_raise_radical w hr hs hh (divisor_within w hr ns rs) est
  have hm := count_add w hd hd dd
  have nm := abc_add_live w hd hd nd dd
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hs sk
  have ny := abc_power_live w hs ns sk
  have hu := abc_power_count w hj jd
  obtain ⟨A,xm,_⟩ := abc_power w hx (abc_power_live w hc nc ck) hm
  obtain ⟨B,ym,hB,_⟩ := abc_power w hy ny hm
  obtain ⟨C,hC,sB⟩ := cd_mul w hs hB
  obtain ⟨E,_,hC'⟩ := cd_mul w hh hC
  obtain ⟨L,lL⟩ := (an_group w).reversible.toProbeSum.total l e
  have AE := bound A C E ⟨abc_power_iterate w ck xm km,
    ⟨L,lL,rpow_succ (abc_power_iterate w sk ym km) lL sB⟩,hC'⟩
  obtain ⟨U,hU,uu⟩ := cd_mul w hu hu
  obtain ⟨V,_,UB⟩ := cd_mul w hU hB
  have tm := (rpow_product w jy (rpow_add w jd jd dd uu) ym).mpr UB
  have VA := abc_power_strict w (count_mul w hj hy jy) (aq_live w jy nj ny)
    hx (abc_power_live w hc nc ck) tx nm tm xm
  refine (abc_order w hu hs).resolve_right ?_
  intro su
  obtain ⟨F,hF,hF'⟩ := cd_mul w hh hs
  obtain ⟨G,_,hG⟩ := cd_mul w hh hu
  obtain ⟨a',ha',_,Fa⟩ := (abc_dilate w hs hu hh nh hF' hG).mp su
  obtain ⟨b',hb',_,hb⟩ := hs'
  obtain ⟨d',hd',_,sd⟩ := su
  have le : Within Q e o h u := within_trans w
    (show Within Q e o h s from ⟨b',hb',hb⟩) ⟨d',hd',sd⟩
  have GU := abc_mul_mono w hh hu le (abc_within_self w u) hG uu
  have FU := within_trans w (show Within Q e o F G from ⟨a',ha',Fa⟩) GU
  have EV := abc_mul_mono w hF hB FU (abc_within_self w B) (am_compose w hF' sB hC') UB
  exact read_no_back w VA (within_trans w AE EV)

#print axioms abc_smooth_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
