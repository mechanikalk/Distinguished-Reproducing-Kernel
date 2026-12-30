import RHPolarSelection
import ThermalMeasuredPool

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

/-- Every admissible count pair supplies strict comparisons on every
    two consecutive nonzero steps. The origin followed by two unit steps
    at counts four and one gives an instance without further input. -/
theorem thermal_pool_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∀ a b d, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q b o →
        IntrinsicSum Q b b d → ro_less Q e o d a →
        ∃ Z U N G W, ModeReading Q e o K L a b Z U N ∧
          (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
            am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
          ∀ z x y, ¬ SameRow Q x o → ¬ SameRow Q y o →
            ∃ w₁ w₂ m₁ m₂ p l u,
              MeasuredCut Q e o K L a b Z U G W z x y w₁ w₂ m₁ m₂ p ∧
              ro_positive Q e o w₁ ∧ ro_positive Q e o w₂ ∧
              ro_positive Q e o m₁ ∧ ro_positive Q e o m₂ ∧ ro_positive Q e o p ∧
              am_mul Q e o w₁ p l ∧ am_mul Q e o w₂ p u ∧
              ro_less Q e o l m₁ ∧ ro_less Q e o m₂ u ∧ PoolComparison Q e o w₁ w₂ m₁ m₂) ∧
      ∃ r s Z U N G W u v i j p, IntrinsicSum Q e e r ∧ IntrinsicSum Q r r s ∧
        rc_count Q e o s ∧ ModeReading Q e o K L s e Z U N ∧
        MeasuredCut Q e o K L s e Z U G W o e e u v i j p ∧
        ro_positive Q e o u ∧ ro_positive Q e o v ∧
        ro_positive Q e o i ∧ ro_positive Q e o j ∧ PoolComparison Q e o u v i j
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨fun _ _ _ ca cb nb bd low => thermal_measured_pool w k' l' ca cb nb bd low,?_⟩
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := total e e
  obtain ⟨s,four⟩ := total r r
  have one := count_one w
  have cr := rc_succ one two
  have cs := count_add w cr cr four
  have low : ro_less Q e o r s := ⟨r,ro_rise w (ro_unit w).1 (ro_unit w) two,four⟩
  obtain ⟨Z,U,N,G,W,read,_,pairs⟩ := thermal_measured_pool w k' l' cs one (am_one_live w) two low
  obtain ⟨u,v,i,j,p,_,_,cut,pu,pv,pi,pj,_,_,_,_,_,cmp⟩ :=
    pairs o e e (am_one_live w) (am_one_live w)
  exact ⟨r,s,Z,U,N,G,W,u,v,i,j,p,two,four,cs,read,cut,pu,pv,pi,pj,cmp⟩

#print axioms thermal_pool_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
