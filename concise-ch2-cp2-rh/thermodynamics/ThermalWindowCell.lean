import ThermalRadialCell
import ThermalSpanReach

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f g h m q u v : X}

/-- A positive quadrance reached by a complete grid has a complementary
    cut on that same grid. The number of steps left to reach the unit
    clears both the form diagonal and the squared radius. -/
theorem thermal_window_cell (w : rw_marked Q e o f M D P)
    (vu : IntrinsicSum Q v u e) (pu : ro_positive Q e o u)
    (cg : rc_count Q e o g) (ug : am_mul Q e o u g e)
    (cell : RadialCell Q e o h q m) (pq : ro_positive Q e o q)
    (reach : SpanReach Q e o v q) :
    ∃ t a b, IntrinsicSum Q q t e ∧ ro_positive Q e o t ∧ SpanReach Q e o v t ∧
      rc_count Q e o a ∧ ro_positive Q e o a ∧ am_mul Q e o u a q ∧
      rc_count Q e o b ∧ ro_positive Q e o b ∧ am_mul Q e o u b t ∧
      IntrinsicSum Q a b g ∧ am_mul Q e o h b g ∧ am_mul Q e o m b a := by
  obtain ⟨em,nm,t,ht,qt⟩ := (thermal_cell_iff w).mp cell
  have pt := inverse_positive w (ro_rise w nm (ro_unit w) (an_swap w em)) ht
  obtain ⟨_,a,ca,ua⟩ := (thermal_span_rank w vu pu).mp reach
  have pa : ro_positive Q e o a :=
    ⟨roc_nonnegative w ca,fun ao => pq.2 ((am_zero w ua).mpr (.inr ao))⟩
  obtain ⟨b,cb,nb,ab⟩ := (roc_gap w ca cg).mp ((ro_dilate w pu ua ug).mpr ⟨t,pt,qt⟩)
  obtain ⟨_,ub',_⟩ := am_total w (ad_axis w ug) b
  have ub := am_move w ub' am_refl am_refl
    ((an_group w).cancel (ag_distrib w ab ua ub' ug) qt am_refl)
  have endpt := (thermal_span_rank w vu pu).mpr ⟨⟨q,pq.1,an_swap w qt⟩,b,cb,ub⟩
  obtain ⟨_,hb',_⟩ := am_total w (ad_axis w ht) b
  have hb := am_move w hb' am_refl am_refl
    ((am_cancel w pu.2 (raq_cross w hb' ub ht) ug).mpr am_refl)
  obtain ⟨_,mb,_⟩ := am_total w (am_star_axis w (ro_self w nm)) b
  have eq := (an_group w).cancel (ad_right w (an_group w) em am_one_left mb hb)
    (an_swap w ab) am_refl
  exact ⟨t,a,b,qt,pt,endpt,ca,pa,ua,cb,⟨roc_nonnegative w cb,nb⟩,ub,ab,hb,
    am_move w mb am_refl am_refl eq⟩

#print axioms thermal_window_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
