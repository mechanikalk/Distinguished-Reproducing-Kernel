import ThermalSpanGrid
import ThermalUnitFloor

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

/-- An arbitrary set of starts for actual spans. Every nonnegative
    reading below the unit falls in exactly one of them, up to row
    agreement. The shared boundary belongs to the next span. -/
def UnitPartition (Q : X → X → Prop) (e o q : X) (R : X → Prop) : Prop :=
  (∀ x, R x → ∃ y, ProjectionSpan Q e o q x y) ∧
  ∀ z, ro_real_square Q e o z → ro_less Q e o z e →
    ∃ x y, R x ∧ ProjectionSpan Q e o q x y ∧ RadialLe Q e o x z ∧ ro_less Q e o z y ∧
      ∀ a b, R a → ProjectionSpan Q e o q a b → RadialLe Q e o a z →
        ro_less Q e o z b → SameRow Q a x

/-- Existence of an exact cover, for all count radii including zero.
    We pull an arbitrary unit reading back to the compact scale. -/
theorem thermal_span_cover (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (em : IntrinsicSum Q e m h)
    (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t)
    (ph : ro_positive Q e o h) (ht : am_mul Q e o h t e) (tm : am_mul Q e o t m q) :
    UnitPartition Q e o q (SpanGrid Q e o q) := by
  have rh := ad_axis w ht
  have rt := ad_axis w tm
  refine ⟨fun _ grid => grid.2,?_⟩
  intro z nz ze
  obtain ⟨v,hz,_⟩ := am_total w rh z
  have vh := (ro_dilate w ph hz (am_one_right w rh)).mp ze
  obtain ⟨i,j,ci,ih,ij,iv,vj,unique⟩ := thermal_unit_floor w (rc_succ cm (an_swap w em))
    (ro_product w ph.1 nz hz) vh
  obtain ⟨x,ti,_⟩ := am_total w rt i
  obtain ⟨y,tj,_⟩ := am_total w rt j
  obtain ⟨_,tv',_⟩ := am_total w rt v
  have tv := am_move w tv' am_refl am_refl (am_rev (am_assoc w (am_reverse w ht) hz am_one_left tv'))
  have obs := (thermal_projection_count w cm ci em).1.mpr ih
  have grid := (thermal_span_grid w qt pt ph ht tm ti).mpr ⟨obs,ci⟩
  obtain ⟨nx,le⟩ := (thermal_span_scale w pt ph ht tm ti).mp obs
  have span := (thermal_span_iff w qt pt).mpr ⟨nx,le,ag_distrib w ij ti (am_one_right w rt) tj⟩
  refine ⟨x,y,grid,span,thermal_le_scale w pt.1 iv ti tv,(ro_dilate w pt tv tj).mp vj,?_⟩
  intro a b ga edge az zb
  obtain ⟨_,k,ck,tk⟩ := (thermal_span_rank w qt pt).mp ga.1
  obtain ⟨_,ha',_⟩ := am_total w rh a
  have ha := am_move w ha' am_refl am_refl (am_rev (am_assoc w ht tk am_one_left ha'))
  obtain ⟨l,hb,_⟩ := am_total w rh b
  have kl := ag_distrib w ((thermal_span_iff w qt pt).mp edge).2.2 ha ht hb
  have ki := unique k l ck kl (thermal_le_scale w ph.1 az ha hz) ((ro_dilate w ph hz hb).mp zb)
  exact am_congr w tk ti am_refl ki

#print axioms UnitPartition
#print axioms thermal_span_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
