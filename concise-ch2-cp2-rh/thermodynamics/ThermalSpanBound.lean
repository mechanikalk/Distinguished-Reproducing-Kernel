import ThermalSpanForcing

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

/-- At any count, a cover has either reached the unit already or
    supplied a further start. There is no global Archimedean premise. -/
theorem thermal_cover_advance (w : rw_marked Q e o f M D P)
    (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t)
    {R : X → Prop} (cover : UnitPartition Q e o q R) (cn : rc_count Q e o n) :
    SpanReach Q e o q e ∨
      ∃ x, am_mul Q e o t n x ∧ SpanReach Q e o q x ∧ ro_less Q e o x e := by
  have rt := am_star_axis w (ro_self w pt.1)
  refine rc_induct cn (fun i => SpanReach Q e o q e ∨
    ∃ x, am_mul Q e o t i x ∧ SpanReach Q e o q x ∧ ro_less Q e o x e) ?_ ?_
  · intro i io
    exact .inr ⟨o,am_move w (am_zero_right w rt) am_refl (am_rev io) am_refl,
      fun _ start _ => start o am_refl,(ro_pos_iff w).mp (ro_unit w)⟩
  intro i j ci prev ij
  rcases prev with done|⟨x,ti,reach,xe⟩
  · exact .inl done
  obtain ⟨v,rv,vx⟩ := thermal_span_forced w qt pt cover reach xe
  obtain ⟨y,vy⟩ := cover.1 v rv
  have span := thermal_span_move w qt pt vy vx
  obtain ⟨nx,_,xt⟩ := (thermal_span_iff w qt pt).mp span
  obtain ⟨_,m',_⟩ := am_total w rt j
  have tj := am_move w m' am_refl am_refl
    ((an_group w).single (ag_distrib w ij ti (am_one_right w rt) m') xt)
  rcases ro_total w (ro_self w (ro_add w nx pt.1 xt)) (ro_self w (ro_unit w).1) with eq|lt|gt
  · exact .inl ((thermal_span_rank w qt pt).mpr ⟨thermal_le_same w am_refl,
      j,rc_succ ci ij,am_move w tj am_refl am_refl eq⟩)
  · exact .inr ⟨y,tj,thermal_span_next reach span,lt⟩
  exact False.elim (ro_strict w (thermal_le_lt w (thermal_span_order w qt pt span).2.2 gt) am_refl)

/-- At every radius with a count bound on the form, even an
    unrestricted cover is possible exactly on the count shells. -/
theorem thermal_cover_iff (w : rw_marked Q e o f M D P)
    (em : IntrinsicSum Q e m h) (qt : IntrinsicSum Q q t e)
    (pt : ro_positive Q e o t) (ph : ro_positive Q e o h)
    (ht : am_mul Q e o h t e) (tm : am_mul Q e o t m q)
    (cn : rc_count Q e o n) (hn : RadialLe Q e o h n) :
    (∃ R, UnitPartition Q e o q R) ↔ rc_count Q e o m := by
  constructor
  · rintro ⟨R,cover⟩
    rcases thermal_cover_advance w qt pt cover cn with reach|⟨_,tn,_,lt⟩
    · exact (thermal_span_return_iff w em qt pt ht).mp reach
    have le := thermal_le_scale w pt.1 hn (am_reverse w ht) tn
    exact False.elim (ro_strict w (thermal_le_lt w le lt) am_refl)
  intro cm
  exact ⟨_,thermal_span_cover w cm em qt pt ph ht tm⟩

#print axioms thermal_cover_advance
#print axioms thermal_cover_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
