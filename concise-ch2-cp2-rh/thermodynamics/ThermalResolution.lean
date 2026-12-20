import ThermalRefinedReading
import ThermalCensusGap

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

/-- Even without requiring preservation in the two tally test,
    the existence of a reading forces all the old boundaries to
    recur. Conversely every completed refinement has exactly the
    same readings, including all their representatives. -/
theorem thermal_resolution (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (ra : am_mul Q e o r a e) (sb : am_mul Q e o s b a)
    (nm : ro_real_square Q e o m) (em : IntrinsicSum Q e m h)
    (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t)
    (ht : am_mul Q e o h t e) (tm : am_mul Q e o t m q)
    (other : ShellRow Q e o K L y h p E C J) :
    RefinedReading Q e o K L h H a b G N ↔
      PartitionRefinement Q e o q H ∧ StepLoss Q e o E C Y B G N := by
  have iff' := thermal_refinement_iff (H:=H) w kc lp nm em qt pt ht tm
  constructor
  · intro read
    refine ⟨iff'.mpr ?_,thermal_refined_sound w kc lp two three eu sy rb ra sb other read⟩
    obtain ⟨k,i,l,_,_,_,_,_,_,_,_,_,_,_,_,_,kh,ei,el,_,row,base,full,_⟩ := read
    have ci := (thermal_totals_count w ((thermal_tally_iff w kc lp).mp base)).1
    have cl := (thermal_totals_count w ((thermal_tally_iff w kc lp).mp full)).1
    exact ⟨rc_succ cl (an_swap w el),k,rc_succ ci (an_swap w ei),(compact_positive w row.1).2,kh⟩
  rintro ⟨grid,last⟩
  obtain ⟨cH,k,ck,nk,kh⟩ := iff'.mp grid
  exact (thermal_refined_iff w kc lp two three eu sy rb ra sb other ck nk kh cH).mpr last

/-- A shell that does not reach one has two distinct refinements.
    Their form diagonals are three and six. The same pair is
    reconstructed from both. -/
theorem thermal_resolution_half (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (ra : am_mul Q e o r a e) (sb : am_mul Q e o s b a)
    (pa : ro_positive Q e o a) (ae : ro_less Q e o a e) :
    ∃ x h q t p E C J H G N, ap_value Q e o x x a ∧ ShellRow Q e o K L x h p E C J ∧
      IntrinsicSum Q e a h ∧ IntrinsicSum Q q t e ∧ am_mul Q e o h t e ∧
      (¬ SpanReach Q e o q e) ∧ IntrinsicSum Q s s H ∧ ro_less Q e o s H ∧
      PartitionRefinement Q e o q s ∧ PartitionRefinement Q e o q H ∧
      RefinedReading Q e o K L h s a b G N ∧ RefinedReading Q e o K L h H a b G N := by
  obtain ⟨h,ea⟩ := (an_group w).reversible.toProbeSum.total e a
  obtain ⟨x,p,E,C,J,xx,row⟩ := thermal_curve_at w kc lp pa.1 ea
  obtain ⟨q,t,qt,pt,ht,ta,_⟩ := thermal_span_sphere (U':=SameRow Q x) w kc lp am_refl xx ea
  obtain ⟨_,G,N,_,loss,_⟩ := thermal_raw_shell w kc lp two three eu sy rb row
  have cr := rc_succ (count_one w) two
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have cs := rc_succ cr three
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨H,ss⟩ := (an_group w).reversible.toProbeSum.total s s
  obtain ⟨_,rh,_⟩ := am_total w (ad_axis w ra) h
  have rs := am_move w rh am_refl am_refl ((an_group w).single
    (ag_distrib w ea (am_one_right w (ad_axis w ra)) ra rh) three)
  obtain ⟨c,rr,_⟩ := am_total w (ad_axis w ra) r
  have ch := am_compose w rr rs (thermal_twice w two ss)
  have low := (thermal_refinement_iff w kc lp pa.1 ea qt pt ht ta).mpr ⟨cs,r,cr,pr.2,rs⟩
  have high := (thermal_refinement_iff w kc lp pa.1 ea qt pt ht ta).mpr
    ⟨count_add w cs cs ss,c,count_mul w cr cr rr,(ro_times w pr pr rr).2,ch⟩
  exact ⟨x,h,q,t,p,E,C,J,H,G,N,xx,row,ea,qt,ht,
    fun reach => thermal_subunit_noncount w pa ae ((thermal_span_return_iff w ea qt pt ht).mp reach),
    ss,⟨s,ps,ss⟩,low,high,
    (thermal_resolution w kc lp two three eu sy rb ra sb pa.1 ea qt pt ht ta row).mpr ⟨low,loss⟩,
    (thermal_resolution w kc lp two three eu sy rb ra sb pa.1 ea qt pt ht ta row).mpr ⟨high,loss⟩⟩

#print axioms thermal_resolution
#print axioms thermal_resolution_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
