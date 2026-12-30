import ThermalLiftCoprime
import ThermalSpanGrid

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

/-- Within one measurement the positive difference between two
    reachable endpoints is itself reachable. This is a statement
    about endpoints, not an assumption about subtracting states. -/
theorem thermal_span_gap (w : rw_marked Q e o f M D P)
    (vu : IntrinsicSum Q v u e) (pu : ro_positive Q e o u)
    (first : SpanReach Q e o v x) (next : SpanReach Q e o v y)
    (pd : ro_positive Q e o d) (xd : IntrinsicSum Q x d y) :
    SpanReach Q e o v d := by
  obtain ⟨_,i,ci,ui⟩ := (thermal_span_rank w vu pu).mp first
  obtain ⟨le,j,cj,uj⟩ := (thermal_span_rank w vu pu).mp next
  obtain ⟨k,ck,_,uk⟩ := thermal_count_multiple w pu pd ci cj ui uj xd
  exact (thermal_span_rank w vu pu).mpr
    ⟨thermal_le_trans w ⟨x,ro_product w pu.1 (roc_nonnegative w ci) ui,an_swap w xd⟩ le,k,ck,uk⟩

/-- A second measurement reaches two endpoints one original
    width apart precisely when it retains every original endpoint. -/
theorem thermal_span_adjacent (w : rw_marked Q e o f M D P)
    (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t)
    (first : SpanReach Q e o q x) (next : SpanReach Q e o q y)
    (xt : IntrinsicSum Q x t y) (vu : IntrinsicSum Q v u e) (pu : ro_positive Q e o u) :
    (SpanReach Q e o v x ∧ SpanReach Q e o v y) ↔
      ∀ z, SpanReach Q e o q z → SpanReach Q e o v z := by
  refine ⟨?_,fun keep => ⟨keep x first,keep y next⟩⟩
  rintro ⟨left,right⟩ z reach
  obtain ⟨_,i,ci,ui⟩ := (thermal_span_rank w vu pu).mp (thermal_span_gap w vu pu left right pt xt)
  obtain ⟨le,k,ck,tk⟩ := (thermal_span_rank w qt pt).mp reach
  obtain ⟨j,ik,_⟩ := am_total w (am_star_axis w (rc_self w ci)) k
  exact (thermal_span_rank w vu pu).mpr ⟨le,j,count_mul w ci ck ik,thermal_reassociate w ui ik tk⟩

#print axioms thermal_span_gap
#print axioms thermal_span_adjacent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
