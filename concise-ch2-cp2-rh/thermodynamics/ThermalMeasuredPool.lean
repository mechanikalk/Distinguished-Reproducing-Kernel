import ThermalAdjacentWeights
import ThermalPoolComparison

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

/-- Measure the intervals before comparing their report. The comparison
    introduces no assumption on either the cut or its amplitude. -/
theorem thermal_measured_pool (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a) :
    ∃ Z U N G W, ModeReading Q e o K L a b Z U N ∧
      (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
        am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
      ∀ z x y, ¬ SameRow Q x o → ¬ SameRow Q y o →
        ∃ w₁ w₂ m₁ m₂ p l u,
          MeasuredCut Q e o K L a b Z U G W z x y w₁ w₂ m₁ m₂ p ∧
          ro_positive Q e o w₁ ∧ ro_positive Q e o w₂ ∧
          ro_positive Q e o m₁ ∧ ro_positive Q e o m₂ ∧ ro_positive Q e o p ∧
          am_mul Q e o w₁ p l ∧ am_mul Q e o w₂ p u ∧
          ro_less Q e o l m₁ ∧ ro_less Q e o m₂ u ∧ PoolComparison Q e o w₁ w₂ m₁ m₂ := by
  obtain ⟨Z,U,N,G,W,read,raw,pairs⟩ := thermal_adjacent_weights w k' l' ca cb nb bd low
  refine ⟨Z,U,N,G,W,read,raw,?_⟩
  intro z x y nx ny
  obtain ⟨u,v,i,j,p,l,h,pu,pv,pi,pj,pp,up,vp,li,jh,cut⟩ := pairs z x y nx ny
  exact ⟨u,v,i,j,p,l,h,cut,pu,pv,pi,pj,pp,up,vp,li,jh,
    thermal_pool_comparison w k' l' pu pv pi pj pp up vp li jh⟩

#print axioms thermal_measured_pool
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
