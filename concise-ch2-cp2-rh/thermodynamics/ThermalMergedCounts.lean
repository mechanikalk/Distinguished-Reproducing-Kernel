import ThermalLiftMerge
import ThermalLiftIntersection
import ThermalResolvedWeight
import ThermalRetainedPeak

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- A single measured product does three jobs. It retains all
    boundaries of two consecutive partitions, has the product of
    their two report counts, and gives the same positive weight
    when both endpoints are read at this one resolution. -/
theorem thermal_merged_counts (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {b' : X}
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (ra : am_mul Q e o r a e) (sb : am_mul Q e o s b' a)
    {U' : X → Prop} (peak : RadiusPeak Q e o U' x m)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ d n h H c C q t v z g R l y i b x₁ p d₁ j x₂ p₂ E J,
      K x x d ∧ RadiusPeak Q e o (RetainedRows Q e o K L U') d n ∧ ro_less Q e o m n ∧
      IntrinsicSum Q e m h ∧ IntrinsicSum Q e n H ∧
      am_mul Q e o h h c ∧ am_mul Q e o h c d ∧ am_mul Q e o d d n ∧
      am_mul Q e o H H C ∧ am_mul Q e o h H g ∧ am_mul Q e o c C R ∧
      am_mul Q e o g g R ∧ ro_less Q e o h H ∧ ro_less Q e o H g ∧
      IntrinsicSum Q q t e ∧ am_mul Q e o h t e ∧ IntrinsicSum Q v z e ∧ am_mul Q e o H z e ∧
      (∀ a, ap_value Q e o a a q → MatchedRows Q e o K L U' a) ∧
      (∀ a, ap_value Q e o a a v → MatchedRows Q e o K L (RetainedRows Q e o K L U') a) ∧
      UnitPartition Q e o q (SpanGrid Q e o q) ∧ UnitPartition Q e o v (SpanGrid Q e o v) ∧
      ProjectionCensus Q e o m h c ∧ ProjectionCensus Q e o n H C ∧
      SpanReach Q e o q t ∧ ¬ SpanReach Q e o v t ∧
      (∀ a, (SpanReach Q e o q a ∧ SpanReach Q e o v a) ↔ SameRow Q a o ∨ SameRow Q a e) ∧
      IntrinsicSum Q e l g ∧ ap_value Q e o y y l ∧ IntrinsicSum Q i b e ∧ ro_positive Q e o b ∧
      am_mul Q e o g b e ∧ (∀ a, ap_value Q e o a a i → MatchedRows Q e o K L (SameRow Q y) a) ∧
      UnitPartition Q e o i (SpanGrid Q e o i) ∧ ProjectionCensus Q e o l g R ∧
      (∀ a, SpanReach Q e o q a → SpanReach Q e o i a) ∧
      (∀ a, SpanReach Q e o v a → SpanReach Q e o i a) ∧
      (∀ a w, IntrinsicSum Q a w e → ro_positive Q e o w →
        (((∀ j, SpanReach Q e o q j → SpanReach Q e o a j) ∧
          (∀ j, SpanReach Q e o v j → SpanReach Q e o a j)) ↔
          ∀ j, SpanReach Q e o i j → SpanReach Q e o a j)) ∧
      ShellRow Q e o K L x₁ h p d₁ c j ∧ ShellRow Q e o K L x₂ H p₂ E C J ∧
      (∃ W, ro_positive Q e o W ∧ ShellWeight Q e o K L Y B h d₁ j H W ∧
        ∀ a, ShellWeight Q e o K L Y B h d₁ j H a ↔ SameRow Q a W) ∧
      ∀ W, ShellWeight Q e o K L Y B h d₁ j H W ↔
        ∃ A F G N, RefinedReading Q e o K L h g a b' A F ∧
          RefinedReading Q e o K L H g a b' G N ∧ IntrinsicSum Q A W G := by
  obtain ⟨d,n,h,c',kd,_,em,hh',hc',dd,mn,_,next,_⟩ := thermal_retained_peak w kc lp peak
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  have eh : ro_less Q e o e h := ⟨m,pm,em⟩
  have ph := ro_rise w pm.1 (ro_unit w) (an_swap w em)
  have ch := rc_succ cm (an_swap w em)
  obtain ⟨q,t,qt,pt,ht,tm,sphere⟩ := thermal_span_sphere w kc lp peak.1 peak.2.1 em
  obtain ⟨H,v,z,en,vz,pz,hz,zn,later,_,newCover⟩ :=
    thermal_span_next_cover w kc lp em qt pt ht hh' hc' dd next ((thermal_span_return_iff w em qt pt ht).mpr cm)
  have hlt := (thermal_translate w em en).mp mn
  obtain ⟨x₁,p,d₁,c,j,_,row⟩ := thermal_curve_at w kc lp pm.1 em
  obtain ⟨_,hh,_,_⟩ := thermal_coefficients w kc lp row
  have hc := am_move w hc' am_refl (am_congr w hh' hh am_refl am_refl) am_refl
  have cd := count_mul w ch (count_mul w ch ch hh) hc
  have cn := count_mul w cd cd dd
  have cH := rc_succ cn (an_swap w en)
  have pH := ro_rise w (roc_nonnegative w cn) (ro_unit w) (an_swap w en)
  obtain ⟨x₂,p₂,E,C,J,_,other⟩ := thermal_curve_at w kc lp (roc_nonnegative w cn) en
  obtain ⟨_,HH,_,_⟩ := thermal_coefficients w kc lp other
  obtain ⟨_,g,_,_,R,_,product,hH,_,_,cc,_⟩ := thermal_step w kc lp row other
  have gg := (thermal_coefficients w kc lp product).2.1
  have cg := count_mul w ch cH hH
  have Hh := aq_comm w hH (ad_axis w HH)
  have Hlt := (ro_dilate w pH (am_one_right w (ad_axis w HH)) Hh).mp eh
  obtain ⟨l,y,i,b,cl,el,yy,ib,pb,gb,bl,merged,cov,grid⟩ :=
    thermal_lift_grid w kc lp ch ph.2 (roc_nonnegative w cn) en hH cg gg
  obtain ⟨seen,lost,least⟩ := thermal_lift_merge w ch eh hh hc dd en hH
    qt (ro_product w pt.1 pm.1 tm) pt ht vz (ro_product w pz.1 (roc_nonnegative w cn) zn) pz hz
    ib (ro_product w pb.1 (roc_nonnegative w cl) bl) pb gb
  obtain ⟨left,right⟩ := (least i b ib pb).mpr (fun _ edge => edge)
  exact ⟨d,n,h,H,c,C,q,t,v,z,g,R,l,y,i,b,x₁,p,d₁,j,x₂,p₂,E,J,kd,next,mn,em,en,hh,hc,dd,HH,
    hH,cc,gg,hlt,Hlt,qt,ht,vz,hz,sphere,later,thermal_span_cover w cm em qt pt ph ht tm,newCover,
    (thermal_census_shape w cm em hh).mpr ⟨am_refl,am_refl⟩,
    (thermal_census_shape w cn en HH).mpr ⟨am_refl,am_refl⟩,seen,lost,
    thermal_lift_intersection w ch hh hc dd en qt pt ht vz pz hz,el,yy,ib,pb,gb,merged,cov,grid,
    left,right,least,row,other,
    thermal_resolved_weight w kc lp two three eu sy rb ra sb row other hlt cH pH.2 Hh cg ch ph.2 hH cg⟩

#print axioms thermal_merged_counts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
