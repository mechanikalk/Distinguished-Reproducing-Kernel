import ThermalLiftCoprime
import ThermalLiftReach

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

/-- For consecutive peaks the first positive endpoint is lost.
    A test sphere retains both sets of boundaries exactly when it
    retains the set for the product of the two form diagonals. -/
theorem thermal_lift_merge (w : rw_marked Q e o f M D P)
    (ch : rc_count Q e o h) (eh : ro_less Q e o e h)
    (hh : am_mul Q e o h h c) (hc : am_mul Q e o h c d) (dd : am_mul Q e o d d n)
    (en : IntrinsicSum Q e n H) (hH : am_mul Q e o h H g)
    (qt : IntrinsicSum Q q t e) (nq : ro_real_square Q e o q)
    (pt : ro_positive Q e o t) (ht : am_mul Q e o h t e)
    (vu : IntrinsicSum Q v u e) (nv : ro_real_square Q e o v)
    (pu : ro_positive Q e o u) (Hu : am_mul Q e o H u e)
    (ab : IntrinsicSum Q a b e) (na : ro_real_square Q e o a)
    (pb : ro_positive Q e o b) (gb : am_mul Q e o g b e) :
    SpanReach Q e o q t ∧ ¬ SpanReach Q e o v t ∧
      ∀ y z, IntrinsicSum Q y z e → ro_positive Q e o z →
        (((∀ i, SpanReach Q e o q i → SpanReach Q e o y i) ∧
          (∀ i, SpanReach Q e o v i → SpanReach Q e o y i)) ↔
          ∀ i, SpanReach Q e o a i → SpanReach Q e o y i) := by
  have cc := count_mul w ch ch hh
  have cd := count_mul w ch cc hc
  obtain ⟨l,prod,_⟩ := am_total w (am_star_axis w (rc_self w cc)) d
  have cl := count_mul w cc cd prod
  have hl := thermal_reassociate w hc prod dd
  have ph := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) eh)
  refine ⟨(thermal_span_rank w qt pt).mpr
    ⟨⟨q,nq,an_swap w qt⟩,e,count_one w,am_one_right w (ad_axis w (am_reverse w ht))⟩,?_,?_⟩
  · intro keep
    obtain ⟨_,i,ci,ui⟩ := (thermal_span_rank w vu pu).mp keep
    have Ht := thermal_reassociate w Hu ui am_one_left
    have ih := am_compose w Ht (am_reverse w ht) (am_one_right w (ad_axis w Hu))
    exact thermal_no_large_divisor w ch eh
      (thermal_lift_coprime w ph cl hl en ci ih (count_one w) (am_one_live w) am_one_left)
  intro y z yz pz
  obtain ⟨x,_,_,_,_,xz,_⟩ := am_inverse w (am_star_axis w (ro_self w pz.1)) pz.2
  have left := thermal_lift_reach w qt nq pt ht yz pz xz
  have right := thermal_lift_reach w vu nv pu Hu yz pz xz
  have both := thermal_lift_reach w ab na pb gb yz pz xz
  have join := thermal_lift_product (x:=x) w ch ph cl hl en hH
  constructor
  · rintro ⟨lft,rgt⟩
    exact both.mpr (join.mp ⟨left.mp lft,right.mp rgt⟩)
  intro all
  obtain ⟨i,j⟩ := join.mpr (both.mp all)
  exact ⟨left.mpr i,right.mpr j⟩

#print axioms thermal_lift_merge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
