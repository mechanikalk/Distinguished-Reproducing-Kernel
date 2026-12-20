import ThermalSpanNext
import ThermalProjectionCensus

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

/-- Multiplying a measured diagonal by a count clears that
    diagonal exactly when it clears the squared radius. -/
theorem thermal_lift_count (w : rw_marked Q e o f M D P)
    (ck : rc_count Q e o k) (nm : ro_real_square Q e o m)
    (em : IntrinsicSum Q e m h) (kh : am_mul Q e o k h x) (km : am_mul Q e o k m a) :
    rc_count Q e o x ↔ rc_count Q e o a := by
  have ka := ag_distrib w em (am_one_right w (ad_axis w kh)) km kh
  refine ⟨?_,fun ca => count_add w ck ca ka⟩
  intro cx
  rcases ro_cases w a with ao|live
  · exact rc_null ao
  have pa : ro_positive Q e o a := ⟨ro_product w (roc_nonnegative w ck) nm km,live⟩
  obtain ⟨b,cb,_,kb⟩ := (roc_gap w ck cx).mp ⟨a,pa,ka⟩
  exact count_move w cb ((an_group w).cancel kb ka am_refl)

/-- An actual count numerator supplies the scaled diagonal. -/
theorem thermal_lift_clear (w : rw_marked Q e o f M D P)
    (ck : rc_count Q e o k) (nm : ro_real_square Q e o m)
    (em : IntrinsicSum Q e m h) (km : am_mul Q e o k m a) (ca : rc_count Q e o a) :
    ∃ x, am_mul Q e o k h x ∧ rc_count Q e o x := by
  obtain ⟨x,kh,_⟩ := am_total w (ad_axis w km) h
  exact ⟨x,kh,(thermal_lift_count w ck nm em kh km).mpr ca⟩

/-- A positive count scaling with an integral diagonal supplies
    a shell of its own. The perpendicular readings partition the
    unit and the two census ranges are realized on that shell. -/
theorem thermal_lift_grid (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (nm : ro_real_square Q e o m) (em : IntrinsicSum Q e m h)
    (kh : am_mul Q e o k h x) (cx : rc_count Q e o x) (xx : am_mul Q e o x x B) :
    ∃ u y q t, rc_count Q e o u ∧ IntrinsicSum Q e u x ∧ ap_value Q e o y y u ∧
      IntrinsicSum Q q t e ∧ ro_positive Q e o t ∧ am_mul Q e o x t e ∧ am_mul Q e o t u q ∧
      (∀ z, ap_value Q e o z z q → MatchedRows Q e o K L (SameRow Q y) z) ∧
      UnitPartition Q e o q (SpanGrid Q e o q) ∧ ProjectionCensus Q e o u x B := by
  have ph := ro_rise w nm (ro_unit w) (an_swap w em)
  have px := ro_times w ⟨roc_nonnegative w ck,nk⟩ ph kh
  obtain ⟨u,cu,eu⟩ := thermal_count_before w cx px
  obtain ⟨y,_,yy,_⟩ := (thermal_projection_iff (m:=u) (a:=u) w).mpr
    ⟨roc_nonnegative w cu,thermal_le_same w am_refl⟩
  obtain ⟨q,t,qt,pt,xt,tu,sphere⟩ := thermal_span_sphere (U':=SameRow Q y) w kc lp am_refl yy eu
  exact ⟨u,y,q,t,cu,eu,yy,qt,pt,xt,tu,sphere,thermal_span_cover w cu eu qt pt px xt tu,
    (thermal_census_shape w cu eu xx).mpr ⟨am_refl,am_refl⟩⟩

#print axioms thermal_lift_count
#print axioms thermal_lift_clear
#print axioms thermal_lift_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
