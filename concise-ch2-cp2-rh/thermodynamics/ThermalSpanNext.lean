import ThermalSpanBound
import ThermalPartnerProjection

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

/-- A radius actually attained in a collection supplies the whole
    matched sphere and the reciprocal spread needed for the spans. -/
theorem thermal_span_sphere (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (ux : U' x) (xx : ap_value Q e o x x m)
    (em : IntrinsicSum Q e m h) :
    ∃ q t, IntrinsicSum Q q t e ∧ ro_positive Q e o t ∧
      am_mul Q e o h t e ∧ am_mul Q e o t m q ∧
      ∀ z, ap_value Q e o z z q → MatchedRows Q e o K L U' z := by
  obtain ⟨_,q,t,_,qt,pt,tm,sphere⟩ := thermal_pair_sphere w kc lp ux xx
  obtain ⟨_,th,_⟩ := am_total w (ad_axis w tm) h
  have te := am_move w th am_refl am_refl ((an_group w).single
    (ag_distrib w em (am_one_right w (ad_axis w tm)) tm th) (an_swap w qt))
  exact ⟨q,t,qt,pt,am_reverse w te,tm,sphere⟩

/-- Exact reproduction of the unit by perpendicular readings passes
    to the next attained maximum. Its count is obtained in the proof. -/
theorem thermal_span_next_cover (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (em : IntrinsicSum Q e m h) (qt : IntrinsicSum Q q t e)
    (pt : ro_positive Q e o t) (ht : am_mul Q e o h t e)
    (hh : am_mul Q e o h h c) (hc : am_mul Q e o h c d) (dd : am_mul Q e o d d n)
    {V' : X → Prop} (peak : RadiusPeak Q e o V' d n)
    (reach : SpanReach Q e o q e) :
    ∃ H v u, IntrinsicSum Q e n H ∧ IntrinsicSum Q v u e ∧
      ro_positive Q e o u ∧ am_mul Q e o H u e ∧ am_mul Q e o u n v ∧
      (∀ z, ap_value Q e o z z v → MatchedRows Q e o K L V' z) ∧
      SpanReach Q e o v e ∧ UnitPartition Q e o v (SpanGrid Q e o v) := by
  have cm := (thermal_span_return_iff w em qt pt ht).mp reach
  have ch := rc_succ cm (an_swap w em)
  have cd := count_mul w ch (count_mul w ch ch hh) hc
  have cn := count_mul w cd cd dd
  obtain ⟨H,en⟩ := (an_group w).reversible.toProbeSum.total e n
  have ph := ro_rise w (ro_diag w peak.2.1) (ro_unit w) (an_swap w en)
  obtain ⟨v,u,vu,pu,hu,un,sphere⟩ := thermal_span_sphere w kc lp peak.1 peak.2.1 en
  exact ⟨H,v,u,en,vu,pu,hu,un,sphere,(thermal_span_return_iff w en vu pu hu).mpr cn,
    thermal_span_cover w cn en vu pu ph hu un⟩

#print axioms thermal_span_sphere
#print axioms thermal_span_next_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
