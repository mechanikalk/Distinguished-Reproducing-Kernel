import ThermalMeanBlock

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

/-- Compare a secant across any positive block with its two
    neighboring single increments. -/
theorem thermal_mean_span (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (nx : ¬ SameRow Q x e)
    (pm : ro_positive Q e o m) (ma : CountMean Q e o x m a)
    (md : MeanStep Q e o x m d) (cn : rc_count Q e o n)
    (pn : ro_positive Q e o n) (ml : IntrinsicSum Q m n l)
    (lb : CountMean Q e o x l b) (lu : MeanStep Q e o x l u)
    (nc : am_mul Q e o n c v) (av : IntrinsicSum Q a v b) :
    (ro_less Q e o e x → RadialLe Q e o d c ∧ ro_less Q e o c u) ∧
    (ro_less Q e o x e → RadialLe Q e o c d) := by
  have rm := ad_axis w nc
  obtain ⟨p,np,_⟩ := am_total w rm d
  obtain ⟨q,nq,_⟩ := am_total w rm u
  have cm : rc_count Q e o m := by
    obtain ⟨_,_,my,_⟩ := ma
    exact rpow_count my
  have span := thermal_mean_block w px nx cm pm ma md cn ml lb lu av np nq
  have pull : ∀ {i j P' Q'}, am_mul Q e o n i P' → am_mul Q e o n j Q' →
      RadialLe Q e o P' Q' → RadialLe Q e o i j := by
    rintro i j P' Q' ni nj ⟨z,nz,pz⟩
    rcases ro_cases w z with zo|live
    · exact thermal_le_same w ((am_cancel w pn.2 ni nj).mpr ((rc_add_zero w zo).mp pz))
    obtain ⟨b',pb,ib⟩ := (ro_dilate w pn ni nj).mpr ⟨z,⟨nz,live⟩,pz⟩
    exact ⟨b',pb.1,ib⟩
  exact ⟨fun ex => ⟨pull np nc (span.1 ex).2.1,
    (ro_dilate w pn nc nq).mpr ((span.1 ex).2.2.2 pn.2)⟩,
    fun xe => pull nc np (span.2 xe).2⟩

/-- Every positive count admits a predecessor in the count
    relation. This says nothing about a predecessor of a state. -/
theorem thermal_count_before (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (pm : ro_positive Q e o m) :
    ∃ i, rc_count Q e o i ∧ IntrinsicSum Q e i m := by
  refine rc_induct cm (fun j => ¬ SameRow Q j o →
    ∃ i, rc_count Q e o i ∧ IntrinsicSum Q e i j) ?_ ?_ pm.2
  · exact fun _ jo nj => False.elim (nj jo)
  exact fun i _ ci _ ij _ => ⟨i,ci,an_swap w ij⟩

theorem thermal_slope_unit (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (nx : ¬ SameRow Q x e)
    (cm : rc_count Q e o m) (pm : ro_positive Q e o m)
    (ed : MeanStep Q e o x e d) (mu : MeanStep Q e o x m u) :
    (ro_less Q e o e x → RadialLe Q e o d u) ∧
    (ro_less Q e o x e → RadialLe Q e o u d) := by
  obtain ⟨i,ci,ei⟩ := thermal_count_before w cm pm
  have rx := am_star_axis w (ro_self w px.1)
  obtain ⟨a,_,ea⟩ := thermal_count_mean w rx (count_one w) (ro_unit w)
  obtain ⟨b,_,mb⟩ := thermal_count_mean w rx cm pm
  obtain ⟨v,av⟩ := (an_group w).reversible.onto a b
  have ri := am_star_axis w (rc_self w ci)
  obtain ⟨p,ip,_⟩ := am_total w ri d
  obtain ⟨q,iq,_⟩ := am_total w ri u
  have result := thermal_mean_block w px nx (count_one w) (ro_unit w) ea ed ci ei mb mu av ip iq
  exact ⟨fun ex => (result.1 ex).1,fun xe => (result.2 xe).1⟩

#print axioms thermal_mean_span
#print axioms thermal_count_before
#print axioms thermal_slope_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
