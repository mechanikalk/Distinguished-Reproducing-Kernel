import ThermalLiftCoprime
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
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- At consecutive peaks the only boundaries shared by the two
    measured partitions are the origin and the unit. A common
    boundary z gives two counts i = h z and j = H z. The equation
    i H = j h forces a nonzero i to be a count multiple of h. -/
theorem thermal_lift_intersection (w : rw_marked Q e o f M D P)
    (ch : rc_count Q e o h)
    (hh : am_mul Q e o h h c) (hc : am_mul Q e o h c d) (dd : am_mul Q e o d d n)
    (en : IntrinsicSum Q e n H) (qt : IntrinsicSum Q q t e)
    (pt : ro_positive Q e o t) (ht : am_mul Q e o h t e)
    (vu : IntrinsicSum Q v u e) (pu : ro_positive Q e o u) (Hu : am_mul Q e o H u e) :
    ∀ z, (SpanReach Q e o q z ∧ SpanReach Q e o v z) ↔ SameRow Q z o ∨ SameRow Q z e := by
  have cc := count_mul w ch ch hh
  have cd := count_mul w ch cc hc
  have cH := rc_succ (count_mul w cd cd dd) (an_swap w en)
  intro z
  constructor
  · rintro ⟨first,second⟩
    obtain ⟨le,i,ci,ti⟩ := (thermal_span_rank w qt pt).mp first
    obtain ⟨_,j,cj,uj⟩ := (thermal_span_rank w vu pu).mp second
    rcases ro_cases w i with io|ni
    · exact .inl ((am_zero w ti).mpr (.inr io))
    obtain ⟨l,prod,_⟩ := am_total w (am_star_axis w (rc_self w cc)) d
    have hl := thermal_reassociate w hc prod dd
    have hz := thermal_reassociate w ht ti am_one_left
    have Hz := thermal_reassociate w Hu uj am_one_left
    obtain ⟨_,hj,_⟩ := am_total w (ad_axis w ht) j
    have jh := aq_comm w hj (am_star_axis w (rc_self w cj))
    have iH := aq_comm w (raq_cross w hz Hz hj) (am_star_axis w (rc_self w ci))
    have ph := inverse_positive w pt (am_reverse w ht)
    obtain ⟨k,ck,nk,hk⟩ := thermal_lift_coprime w ph
      (count_mul w cc cd prod) hl en cj jh ci ni iH
    have zk := (am_cancel w ph.2 hz hk).mpr am_refl
    have cz := count_move w ck (am_rev zk)
    rcases ro_total w (rc_self w cz) (rc_self w (count_one w)) with same|lt|gt
    · exact .inr same
    · exact False.elim (thermal_subunit_noncount w
        ⟨roc_nonnegative w cz,fun zo => nk (am_trans (am_rev zk) zo)⟩ lt cz)
    exact False.elim (ro_strict w (thermal_le_lt w le gt) am_refl)
  rintro (zo|ze)
  · exact ⟨fun _ start _ => start z zo,fun _ start _ => start z zo⟩
  exact ⟨(thermal_span_rank w qt pt).mpr ⟨thermal_le_same w ze,h,ch,
      am_move w (am_reverse w ht) am_refl am_refl (am_rev ze)⟩,
    (thermal_span_rank w vu pu).mpr ⟨thermal_le_same w ze,H,cH,
      am_move w (am_reverse w Hu) am_refl am_refl (am_rev ze)⟩⟩

#print axioms thermal_lift_intersection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
