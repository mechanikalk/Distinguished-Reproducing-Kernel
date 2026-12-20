import ThermalMeanSpan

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

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Reverse a comparison of the signed losses to compare the two
    means. This works on either side of the unit. -/
theorem thermal_mean_increase (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (nx : ¬ SameRow Q x e)
    (pm : ro_positive Q e o m) (ma : CountMean Q e o x m a)
    (cn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (ml : IntrinsicSum Q m n l) (lb : CountMean Q e o x l b) : ro_less Q e o a b := by
  obtain ⟨R,p,mr,mp,ep⟩ := ma
  obtain ⟨S,q,ls,lq,eq'⟩ := lb
  have law := an_group w
  obtain ⟨i,ai⟩ := law.reversible.onto a o
  obtain ⟨j,bj⟩ := law.reversible.onto b o
  obtain ⟨u,mi,_⟩ := am_total w (ad_axis w mp) i
  obtain ⟨v,lj,_⟩ := am_total w (ad_axis w lq) j
  have ru := ro_back w ep (ag_distrib w ai mp mi (am_zero_right w (ad_axis w mp)))
  have sv := ro_back w eq' (ag_distrib w bj lq lj (am_zero_right w (ad_axis w lq)))
  have ji := thermal_mean_order w px nx mr ls pm cn nn ml mi ru lj sv
  obtain ⟨c,aj⟩ := law.reversible.toProbeSum.total a j
  exact (thermal_translate w (an_swap w aj) (an_swap w bj)).mpr ((thermal_translate w aj ai).mp ji)

theorem thermal_mean_floor (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (nx : ¬ SameRow Q x e)
    (eh : IntrinsicSum Q e h x) (pm : ro_positive Q e o m)
    (ma : CountMean Q e o x m a) : RadialLe Q e o h a := by
  have rx := am_star_axis w (ro_self w px.1)
  have unit : CountMean Q e o x e h := ⟨x,h,rpow_one w rx,am_one_left,eh⟩
  have cm : rc_count Q e o m := by
    obtain ⟨_,_,my,_⟩ := ma
    exact rpow_count my
  obtain ⟨i,ci,ei⟩ := thermal_count_before w cm pm
  rcases ro_cases w i with io|ni
  · exact thermal_le_same w (thermal_mean_same w (ro_unit w) ((rc_add_zero w io).mp ei) unit ma)
  obtain ⟨p,pp,hp⟩ := thermal_mean_increase w px nx (ro_unit w) unit ci ni ei ma
  exact ⟨p,pp.1,hp⟩

theorem thermal_strict_weak (w : rw_marked Q e o f M D P)
    (lt : ro_less Q e o a b) (le : RadialLe Q e o b c) : ro_less Q e o a c := by
  obtain ⟨p,pp,ap⟩ := lt
  obtain ⟨q,nq,bq⟩ := le
  obtain ⟨r,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  exact ⟨r,ro_rise w nq pp (an_swap w pq),az_rotate w ap pq bq⟩

/-- Solve for a slope over an arbitrary positive count gap. -/
theorem thermal_mean_chord (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ c v, Aligned Q e c ∧ am_mul Q e o n c v ∧ IntrinsicSum Q a v b := by
  obtain ⟨v,av⟩ := (an_group w).reversible.onto a b
  have rn := am_star_axis w (ro_self w pn.1)
  obtain ⟨c,cv⟩ := ap_divide w rn (az_diff_axis w ra rb av) pn.2
  exact ⟨c,v,ad_axis w cv,aq_comm w cv rn,av⟩

#print axioms thermal_mean_increase
#print axioms thermal_mean_floor
#print axioms thermal_strict_weak
#print axioms thermal_mean_chord
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
