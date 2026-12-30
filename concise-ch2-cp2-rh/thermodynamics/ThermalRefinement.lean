import ThermalLiftGrid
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

/-- A completed measurement at form diagonal H that retains
    every boundary of the old measurement, including zero.
    No count, index or scale multiplier occurs in the test. -/
def PartitionRefinement (Q : X → X → Prop) (e o q H : X) : Prop :=
  ∃ v u, IntrinsicSum Q v u e ∧ ro_positive Q e o u ∧ am_mul Q e o H u e ∧
    SpanReach Q e o v e ∧ (∀ z, SpanReach Q e o q z → SpanReach Q e o v z)

/-- A completed refinement has a positive count multiplier.
    The count of the refined grid is forced by reaching one. -/
theorem thermal_refinement_iff (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (nm : ro_real_square Q e o m) (em : IntrinsicSum Q e m h)
    (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t)
    (ht : am_mul Q e o h t e) (tm : am_mul Q e o t m q) :
    PartitionRefinement Q e o q H ↔
      rc_count Q e o H ∧ ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ am_mul Q e o k h H := by
  have nq := ro_product w pt.1 nm tm
  constructor
  · rintro ⟨v,u,vu,pu,hu,endpt,keep⟩
    obtain ⟨_,i,ci,ui⟩ := (thermal_span_rank w vu pu).mp endpt
    have ih := (am_cancel w pu.2 ui (am_reverse w hu)).mpr am_refl
    exact ⟨count_move w ci ih,(thermal_lift_reach w qt nq pt ht vu pu hu).mp keep⟩
  rintro ⟨cH,k,ck,nk,kh⟩
  obtain ⟨_,hh,_⟩ := am_total w (am_star_axis w (rc_self w cH)) H
  obtain ⟨_,_,v,u,cl,el,_,vu,pu,hu,_⟩ := thermal_lift_grid w kc lp ck nk nm em kh cH hh
  exact ⟨v,u,vu,pu,hu,(thermal_span_return_iff w el vu pu hu).mpr cl,
    (thermal_lift_reach w qt nq pt ht vu pu hu).mpr ⟨k,ck,nk,kh⟩⟩

/-- The domain of complete refinements is determined exactly,
    without postulating that all squared radii are fractions. -/
theorem thermal_refinement_exists (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (nm : ro_real_square Q e o m) (em : IntrinsicSum Q e m h)
    (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t)
    (ht : am_mul Q e o h t e) (tm : am_mul Q e o t m q) :
    (∃ H, PartitionRefinement Q e o q H) ↔
      ∃ k n, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ rc_count Q e o n ∧ am_mul Q e o k m n := by
  constructor
  · rintro ⟨H,grid⟩
    obtain ⟨cH,k,ck,nk,kh⟩ := (thermal_refinement_iff w kc lp nm em qt pt ht tm).mp grid
    obtain ⟨n,km,_⟩ := am_total w (ad_axis w kh) m
    exact ⟨k,n,ck,nk,(thermal_lift_count w ck nm em kh km).mp cH,km⟩
  rintro ⟨k,n,ck,nk,cn,km⟩
  obtain ⟨H,kh,cH⟩ := thermal_lift_clear w ck nm em km cn
  exact ⟨H,(thermal_refinement_iff w kc lp nm em qt pt ht tm).mpr ⟨cH,k,ck,nk,kh⟩⟩

#print axioms PartitionRefinement
#print axioms thermal_refinement_iff
#print axioms thermal_refinement_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
