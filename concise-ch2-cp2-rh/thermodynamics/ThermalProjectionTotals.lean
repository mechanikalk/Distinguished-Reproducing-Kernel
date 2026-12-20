import ThermalProjectionCensus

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

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Accumulate the two measured counts at the shells preceding m.
    Only the ranges of observations and recovered addition are used. -/
def ProjectionTotals (Q : X → X → Prop) (e o m T U : X) : Prop :=
  ∀ G : X → X → X → Prop,
    (∀ i t u, SameRow Q i o → SameRow Q t o → SameRow Q u o → G i t u) →
    (∀ i k t u h c y z, G i t u → IntrinsicSum Q i e k → ProjectionCensus Q e o i h c →
      IntrinsicSum Q t h y → IntrinsicSum Q u c z → G k y z) → G m T U

theorem thermal_projection_totals (w : rw_marked Q e o f M D P) (cm : rc_count Q e o m) :
    ∃ T U, ProjectionTotals Q e o m T U := by
  refine rc_induct cm (fun i => ∃ T U, ProjectionTotals Q e o i T U) ?_ ?_
  · exact fun i io => ⟨o,o,fun _ base _ => base i o o io am_refl am_refl⟩
  rintro i k ci ⟨t,u,total⟩ ik
  obtain ⟨c,kk,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ ci ik))) k
  have census := (thermal_census_shape w ci (an_swap w ik) kk).mpr ⟨am_refl,am_refl⟩
  obtain ⟨y,ty⟩ := (an_group w).reversible.toProbeSum.total t k
  obtain ⟨z,uz⟩ := (an_group w).reversible.toProbeSum.total u c
  exact ⟨y,z,fun G base step => step i k t u k c y z (total G base step) ik census ty uz⟩

theorem thermal_totals_count (w : rw_marked Q e o f M D P)
    (total : ProjectionTotals Q e o m T U) :
    rc_count Q e o m ∧ rc_count Q e o T ∧ rc_count Q e o U := by
  refine total (fun i t u => rc_count Q e o i ∧ rc_count Q e o t ∧ rc_count Q e o u) ?_ ?_
  · exact fun _ _ _ io to' uo => ⟨rc_null io,rc_null to',rc_null uo⟩
  intro i k t u h c y z prior ik census ty uz
  exact ⟨rc_succ prior.1 ik,count_add w prior.2.1 census.1 ty,count_add w prior.2.2 census.2.1 uz⟩

theorem thermal_totals_move (w : rw_marked Q e o f M D P)
    (total : ProjectionTotals Q e o m T U) (tx : SameRow Q T x) (uy : SameRow Q U y) :
    ProjectionTotals Q e o m x y := by
  refine total (fun i t u => ∀ p q, SameRow Q t p → SameRow Q u q →
    ProjectionTotals Q e o i p q) ?_ ?_ x y tx uy
  · intro i t u io to' uo p q tp uq G base _
    exact base i p q io (am_trans (am_rev tp) to') (am_trans (am_rev uq) uo)
  intro i k t u h c j l prior ik census tj ul p q jp lq G base step
  exact step i k t u h c p q (prior t u am_refl am_refl G base step) ik census
    ((ag_rows w am_refl am_refl jp).mp tj) ((ag_rows w am_refl am_refl lq).mp ul)

#print axioms ProjectionTotals
#print axioms thermal_projection_totals
#print axioms thermal_totals_count
#print axioms thermal_totals_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
