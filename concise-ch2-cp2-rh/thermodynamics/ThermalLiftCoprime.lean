import ThermalMassSize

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

/-- H = 1 + h a. If x = i h = k H, subtracting k h a leaves k
    as a positive count multiple of h. The difference is recovered
    from the two counts using the strict gap between them. -/
theorem thermal_lift_coprime (w : rw_marked Q e o f M D P)
    (ph : ro_positive Q e o h) (ca : rc_count Q e o a)
    (ha : am_mul Q e o h a n) (en : IntrinsicSum Q e n H)
    (ci : rc_count Q e o i) (ih : am_mul Q e o i h x)
    (ck : rc_count Q e o k) (nk : ¬ SameRow Q k o) (kH : am_mul Q e o k H x) :
    ∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ am_mul Q e o h j k := by
  have rk := ad_axis w kH
  obtain ⟨b,ak,_⟩ := am_total w (am_star_axis w (rc_self w ca)) k
  obtain ⟨l,kn,_⟩ := am_total w rk n
  have kl := ag_distrib w en (am_one_right w rk) kn kH
  have hb := thermal_reassociate w ha ak (aq_comm w kn (am_closed w ha (ad_axis w ak)))
  exact thermal_count_multiple w ph ⟨roc_nonnegative w ck,nk⟩ (count_mul w ca ck ak)
    ci hb (aq_comm w ih (ad_axis w ha)) (an_swap w kl)

/-- A common multiple of the two form diagonals is exactly a
    multiple of their product. All multipliers are positive counts. -/
theorem thermal_lift_product (w : rw_marked Q e o f M D P)
    (ch : rc_count Q e o h) (ph : ro_positive Q e o h) (ca : rc_count Q e o a)
    (ha : am_mul Q e o h a n) (en : IntrinsicSum Q e n H) (hH : am_mul Q e o h H g) :
    ((∃ i, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ am_mul Q e o i h x) ∧
      (∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ am_mul Q e o k H x)) ↔
      ∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ am_mul Q e o j g x := by
  have cn := count_mul w ch ca ha
  have cH := rc_succ cn (an_swap w en)
  have pH := ro_rise w (roc_nonnegative w cn) (ro_unit w) (an_swap w en)
  have Hh := aq_comm w hH (am_star_axis w (rc_self w cH))
  constructor
  · rintro ⟨⟨i,ci,_,ih⟩,⟨k,ck,nk,kH⟩⟩
    obtain ⟨j,cj,nj,hj⟩ := thermal_lift_coprime w ph ca ha en ci ih ck nk kH
    exact ⟨j,cj,nj,thermal_reassociate w (aq_comm w hj (am_star_axis w (rc_self w cj))) hH kH⟩
  rintro ⟨j,cj,nj,jg⟩
  have pj : ro_positive Q e o j := ⟨roc_nonnegative w cj,nj⟩
  obtain ⟨i,jH,_⟩ := am_total w (ad_axis w jg) H
  obtain ⟨k,jh,_⟩ := am_total w (ad_axis w jg) h
  exact ⟨⟨i,count_mul w cj cH jH,(ro_times w pj pH jH).2,am_compose w jH Hh jg⟩,
    k,count_mul w cj ch jh,(ro_times w pj ph jh).2,am_compose w jh hH jg⟩

#print axioms thermal_lift_coprime
#print axioms thermal_lift_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
