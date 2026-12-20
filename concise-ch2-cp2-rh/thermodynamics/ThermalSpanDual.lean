import ThermalSpanBound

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

/-- Covering with a single sphere requires room for the second
    interval. The only inputs here are the two complementary widths
    and an arbitrary proposed cover. -/
theorem thermal_span_room (w : rw_marked Q e o f M D P)
    (qt : IntrinsicSum Q q t e) (pq : ro_positive Q e o q) (pt : ro_positive Q e o t)
    {R : X → Prop} (cover : UnitPartition Q e o q R) : RadialLe Q e o t q := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have first := (thermal_span_iff (x:=o) (y:=t) w qt pt).mpr
    ⟨ro_zero,⟨q,pq.1,(zero q).1⟩,(zero t).1⟩
  have start : SpanReach Q e o q o := fun _ base _ => base o am_refl
  obtain ⟨v,rv,vt⟩ := thermal_span_forced w qt pt cover (thermal_span_next start first)
    ⟨q,pq,an_swap w qt⟩
  obtain ⟨_,edge⟩ := cover.1 v rv
  exact ((thermal_span_iff w qt pt).mp (thermal_span_move w qt pt edge vt)).2.1

/-- In the opposite order the second sphere always completes the
    first. This determines the cut, without requiring either sphere
    to partition the unit on its own. -/
theorem thermal_mixed_cut (w : rw_marked Q e o f M D P)
    (qt : IntrinsicSum Q q t e) (pq : ro_positive Q e o q) (pt : ro_positive Q e o t) :
    (ProjectionSpan Q e o q o a ∧ ProjectionSpan Q e o t a e) ↔ SameRow Q a t := by
  constructor
  · rintro ⟨edge,_⟩
    exact am_rev ((rc_add_zero w am_refl).mp
      (an_swap w ((thermal_span_iff w qt pt).mp edge).2.2))
  intro at'
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨(thermal_span_iff w qt pt).mpr ⟨ro_zero,⟨q,pq.1,(zero q).1⟩,
    an_swap w ((rc_add_zero w am_refl).mpr (am_rev at'))⟩,
    (thermal_span_iff w (an_swap w qt) pq).mpr ⟨ro_transport w pt.1 (am_rev at'),
      thermal_le_same w at',(ag_rows w at' am_refl am_refl).mpr (an_swap w qt)⟩⟩

theorem thermal_equal_cover (w : rw_marked Q e o f M D P)
    (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t) (eq : SameRow Q q t) :
    UnitPartition Q e o q (SpanGrid Q e o q) := by
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have rt := am_star_axis w (ro_self w pt.1)
  have ht := (ri_double w two).mpr ((ag_rows w eq am_refl am_refl).mp qt)
  exact thermal_span_cover w (count_one w) two qt pt (ro_rise w (ro_unit w).1 (ro_unit w) two)
    ht (am_move w (am_one_right w rt) am_refl am_refl (am_rev eq))

/-- Two separate covers are possible exactly when the cuts agree.
    The forward direction does not assume a bound or a finite family. -/
theorem thermal_dual_cover (w : rw_marked Q e o f M D P)
    (qt : IntrinsicSum Q q t e) (pq : ro_positive Q e o q) (pt : ro_positive Q e o t) :
    ((∃ R, UnitPartition Q e o q R) ∧ (∃ R, UnitPartition Q e o t R)) ↔ SameRow Q q t := by
  constructor
  · rintro ⟨⟨_,left⟩,⟨_,right⟩⟩
    have tq := thermal_span_room w qt pq pt left
    have other := thermal_span_room w (an_swap w qt) pt pq right
    rcases ro_total w (ro_self w pq.1) (ro_self w pt.1) with same|lt|gt
    · exact same
    · exact False.elim (ro_strict w (thermal_le_lt w tq lt) am_refl)
    exact False.elim (ro_strict w (thermal_le_lt w other gt) am_refl)
  intro same
  exact ⟨⟨_,thermal_equal_cover w qt pt same⟩,
    ⟨_,thermal_equal_cover w (an_swap w qt) pq (am_rev same)⟩⟩

#print axioms thermal_span_room
#print axioms thermal_mixed_cut
#print axioms thermal_equal_cover
#print axioms thermal_dual_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
