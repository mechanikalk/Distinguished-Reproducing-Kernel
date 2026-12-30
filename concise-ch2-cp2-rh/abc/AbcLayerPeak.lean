import AbcLayerSequence
import AbcLayerLimit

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
variable {A B C E F H I J K L R S T U V W Y Z : X}

/-- At degree r, the power a^r of any prime power a dividing B
    is contained in the later input. The height arising from the
    exact power law supplies all but one factor p of a^(2r). -/
theorem abc_layer_single (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pa : rpow_at Q e o p s a) (ns : ¬ SameRow Q s o)
    (nr : ¬ SameRow Q r o) (rr : IntrinsicSum Q r r T)
    (ar : rpow_at Q e o a T A) (BA : rpow_at Q e o B r Z) (ab : CountDvd Q e o a B)
    (read : AbcLayerRead Q e o j W Z) (hW : rc_count Q e o W)
    (pW : am_mul Q e o p W L) : Within Q e o A L := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,hm,sr⟩ := cd_mul w (rpow_count pa) (rpow_count BA)
  obtain ⟨n,hn,nm⟩ := (rc_cases hm).resolve_left (aq_live w sr ns nr)
  obtain ⟨t,nn⟩ := plus n n
  obtain ⟨u,tu⟩ := plus t e
  obtain ⟨v,mm⟩ := plus m m
  have uv := abc_fan_next w nm (an_swap w (az_rotate w nn nm tu)) mm
  obtain ⟨b,rb,_⟩ := abc_power w (abc_power_count w hp.1 pa) (abc_power_live w hp.1 hp.2.1 pa)
    (rpow_count BA)
  have pm := abc_power_iterate w pa rb sr
  obtain ⟨c,pu,hc,_⟩ := abc_power w hp.1 hp.2.1 (rc_succ (count_add w hn hn nn) tu)
  obtain ⟨h,_,hW',pick,ch⟩ := read p n m t u b c hp hn nm nn tu pm pu (abc_dvd_power w ab rb BA)
  obtain ⟨_,_,_,_,_,_,_,pt,_⟩ := (abc_common_height w).mp pick
  have cW := within_trans w (divisor_within w hc (abc_positive w pt).2.1 ch) hW'
  have pv := rpow_add w pm pm mm ((rpow_add_iff w rb rb rr).mp ar)
  exact abc_mul_mono w hp.1 hW (abc_within_self w p) cW ((rpow_step w pu uv).mp pv) pW

/-- The loss of one factor disappears because one B works at
    every degree. No multiplicity cap is needed. -/
theorem abc_layer_peak (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (seq : AbcLayerSequence Q e o d h Y B)
    (hp : CountPrime Q e o p) (pa : rpow_at Q e o p s a)
    (ab : CountDvd Q e o a B) : Within Q e o a Y := by
  have plus := (an_group w).reversible.toProbeSum.total
  have ha := abc_power_count w hp.1 pa
  have na := abc_power_live w hp.1 hp.2.1 pa
  rcases hs_row_cases w s o with so|ns
  · have ae := (rpow_zero_iff w (cd_axis w hp.1) so).mp pa
    obtain ⟨g,hg,gY⟩ := (rc_cases hY).resolve_left nY
    exact ⟨g,hg,an_swap w ((ag_rows w am_refl (am_rev ae) am_refl).mp gY)⟩
  apply abc_layer_limit w two ha na hY nY hp.1
  intro t r T A W L dr rr ar YW pW
  obtain ⟨i,hi⟩ := plus h e
  have hd := rc_succ (count_one w) two
  have hr := abc_power_count w hd dr
  have nr := abc_power_live w hd (roc_live w (count_one w) two) dr
  obtain ⟨H,hH,Ti⟩ := cd_mul w (count_add w hr hr rr) (rc_succ hh hi)
  have nH := aq_live w Ti (abc_add_live w hr hr nr rr) (roc_live w hh hi)
  obtain ⟨j,hj,jH⟩ := (rc_cases hH).resolve_left nH
  obtain ⟨Z,BA,_⟩ := abc_power w hB nB hr
  have read := seq t r T i j H H W Z dr rr hi hj jH Ti (abc_within_self w H) YW BA
  exact abc_layer_single w hp pa ns nr rr ar BA ab read (abc_power_count w hY YW) pW

#print axioms abc_layer_single
#print axioms abc_layer_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
