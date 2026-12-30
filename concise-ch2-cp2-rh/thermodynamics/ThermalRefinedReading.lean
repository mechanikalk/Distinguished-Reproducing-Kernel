import ThermalScaleRead
import ThermalRefinement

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

/-- Use the two partition tallies at diagonals k and H=k h.
    Each correction is applied to the corresponding number of
    counted shells. Read the transfer at k on an actual shell.
    The definition contains no weight or signed trial totals. -/
def RefinedReading (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (h H a b G N : X) : Prop :=
  ∃ k i l x p d c j T U V W A F y z, am_mul Q e o k h H ∧
    IntrinsicSum Q e i k ∧ IntrinsicSum Q e l H ∧
    ap_value Q e o x x i ∧ ShellRow Q e o K L x k p d c j ∧
    PartitionTally Q e o i T U ∧ PartitionTally Q e o l V W ∧
    am_mul Q e o i a y ∧ am_mul Q e o i b z ∧ IntrinsicSum Q T y F ∧ IntrinsicSum Q A z U ∧
    ScaleRead Q e o l d c j V W A F a b G N

/-- Any two tallies satisfying this comparison give the measured
    pair. There is no choice of origin for either prefix. -/
theorem thermal_refined_sound (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (ra : am_mul Q e o r a e) (sb : am_mul Q e o s b a)
    (other : ShellRow Q e o K L y h t E C J)
    (trial : RefinedReading Q e o K L h H a b G N) :
    StepLoss Q e o E C Y B G N := by
  obtain ⟨k,i,l,x,p,d,c,j,T,U,V,W,A,F,v,z,kh,ei,el,xx,row,total,tally,ia,ib,tv,az,read⟩ := trial
  obtain ⟨_,_,_,_,loss,_⟩ := thermal_raw_shell w kc lp two three eu sy rb row
  obtain ⟨_,_,ia',ib',tv',az'⟩ := thermal_census_prefix w kc lp two three eu sy rb ra sb
    ((thermal_tally_iff w kc lp).mp total) x k p d c j _ _ xx row loss
  have ff := (an_group w).single
    ((ag_rows w am_refl (am_congr w ia' ia am_refl am_refl) am_refl).mp tv') tv
  have aa := (an_group w).cancel
    ((ag_rows w (am_congr w ib' ib am_refl am_refl) am_refl am_refl).mp (an_swap w az'))
    (an_swap w az) am_refl
  have first : StepLoss Q e o d c Y B A F := by
    obtain ⟨_,_,_,dy,cb,qf,af,pi⟩ := loss
    exact ⟨_,_,_,dy,cb,(ag_rows w am_refl ff am_refl).mp qf,(ag_rows w aa ff am_refl).mp af,pi⟩
  obtain ⟨_,_,_,_,last,_⟩ := thermal_raw_shell w kc lp two three eu sy rb other
  have test := thermal_scaled_tally w kc lp two three eu sy rb ra sb row other first last kh el tally
  have pk := compact_positive w row.1
  obtain ⟨_,kk,kc',_⟩ := thermal_coefficients w kc lp row
  have pc := ro_times w pk pk kk
  obtain ⟨gg,nn⟩ := thermal_scale_read_unique w (ro_times w pk pc kc').2 pc.2 test read
  obtain ⟨_,_,_,ey,cb,qf,af,pi⟩ := last
  exact ⟨_,_,_,ey,cb,(ag_rows w am_refl nn am_refl).mp qf,(ag_rows w gg nn am_refl).mp af,pi⟩

/-- Every completed refinement supplies both tallies and recovers
    every representative of the measured pair. -/
theorem thermal_refined_iff (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (ra : am_mul Q e o r a e) (sb : am_mul Q e o s b a)
    (other : ShellRow Q e o K L y h t E C J)
    (ck : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (kh : am_mul Q e o k h H) (cH : rc_count Q e o H) :
    RefinedReading Q e o K L h H a b G N ↔ StepLoss Q e o E C Y B G N := by
  refine ⟨thermal_refined_sound w kc lp two three eu sy rb ra sb other,?_⟩
  intro last
  have pk : ro_positive Q e o k := ⟨roc_nonnegative w ck,nk⟩
  obtain ⟨i,ci,ei⟩ := thermal_count_before w ck pk
  obtain ⟨l,cl,el⟩ := thermal_count_before w cH (ro_times w pk (compact_positive w other.1) kh)
  obtain ⟨x,p,d,c,j,xx,row⟩ := thermal_curve_at w kc lp (roc_nonnegative w ci) ei
  obtain ⟨_,A,F,_,first,_⟩ := thermal_raw_shell w kc lp two three eu sy rb row
  obtain ⟨T,U,total⟩ := thermal_projection_totals w ci
  obtain ⟨V,W,full⟩ := thermal_projection_totals w cl
  have tally := (thermal_tally_iff w kc lp).mpr full
  obtain ⟨v,z,ia,ib,tv,az⟩ := thermal_census_prefix w kc lp two three eu sy rb ra sb
    total x k p d c j A F xx row first
  exact ⟨k,i,l,x,p,d,c,j,T,U,V,W,A,F,v,z,kh,ei,el,xx,row,(thermal_tally_iff w kc lp).mpr total,
    tally,ia,ib,tv,az,thermal_scaled_tally w kc lp two three eu sy rb ra sb row other first last kh el tally⟩

#print axioms RefinedReading
#print axioms thermal_refined_sound
#print axioms thermal_refined_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
