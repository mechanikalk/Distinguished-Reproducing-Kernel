import ThermalProjectionTotals
import ThermalSpanNext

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

/-- Add the sizes of the two index ranges only when an actual
    perpendicular partition realizes its single readings. No
    transport coefficient or measured weight enters this tally. -/
def PartitionTally (Q : X → X → Prop) (e o m T U : X) : Prop :=
  ∀ G : X → X → X → Prop,
    (∀ i t u, SameRow Q i o → SameRow Q t o → SameRow Q u o → G i t u) →
    (∀ i k t u h c y z, G i t u → IntrinsicSum Q i e k → ProjectionCensus Q e o i h c →
      (∃ q s, UnitPartition Q e o q (SpanGrid Q e o q) ∧
        ∀ a, (∃ v, am_mul Q e o s a v ∧ SpanGrid Q e o q v) ↔
          ShellProjection Q e o i a ∧ rc_count Q e o a) →
      IntrinsicSum Q t h y → IntrinsicSum Q u c z → G k y z) → G m T U

/-- Every term of the original census is realized by the geometry,
    including the origin. Forgetting the witnesses loses no totals. -/
theorem thermal_tally_iff (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    PartitionTally Q e o m T U ↔ ProjectionTotals Q e o m T U := by
  constructor
  · intro tally G base step
    exact tally G base (fun _ _ _ _ _ _ _ _ prior ik census _ ty uz => step _ _ _ _ _ _ _ _
      prior ik census ty uz)
  intro total G base step
  suffices both : rc_count Q e o m ∧ G m T U from both.2
  refine total (fun i t u => rc_count Q e o i ∧ G i t u) ?_ ?_
  · exact fun i t u io to' uo => ⟨rc_null io,base i t u io to' uo⟩
  rintro i k t u h c y z ⟨ci,prior⟩ ik census ty uz
  have pk := ro_rise w (roc_nonnegative w ci) (ro_unit w) ik
  obtain ⟨x,_,xx,_⟩ := (thermal_projection_iff (m:=i) (a:=i) w).mpr
    ⟨roc_nonnegative w ci,thermal_le_same w am_refl⟩
  obtain ⟨q,s,qs,ps,ks,si,_⟩ := thermal_span_sphere (U':=SameRow Q x) w kc lp am_refl xx (an_swap w ik)
  refine ⟨rc_succ ci ik,step _ _ _ _ _ _ _ _ prior ik census
    ⟨q,s,thermal_span_cover w ci (an_swap w ik) qs ps pk ks si,?_⟩ ty uz⟩
  intro a
  constructor
  · rintro ⟨v,sa,grid⟩
    exact (thermal_span_grid w qs ps pk ks si sa).mp grid
  intro read
  obtain ⟨v,sa,_⟩ := am_total w (ad_axis w si) a
  exact ⟨v,sa,(thermal_span_grid w qs ps pk ks si sa).mpr read⟩

#print axioms PartitionTally
#print axioms thermal_tally_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
