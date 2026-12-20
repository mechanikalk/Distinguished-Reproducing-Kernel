import ThermalCutAt
import ThermalEndpointMoments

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

/-- The fixed endpoints with their actual mass comparison and both
    endpoint readings. This is a record of the conclusions at a cut. -/
def ObservedCut (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b Z U G W x y z : X) : Prop :=
  ∃ w₁ w₂ m₁ m₂ p l u,
    CutAt Q e o K L a b Z U G W x y z w₁ w₂ m₁ m₂ p ∧
    ro_positive Q e o w₁ ∧ ro_positive Q e o w₂ ∧
    ro_positive Q e o m₁ ∧ ro_positive Q e o m₂ ∧ ro_positive Q e o p ∧
    am_mul Q e o w₁ p l ∧ am_mul Q e o w₂ p u ∧
    ro_less Q e o l m₁ ∧ ro_less Q e o m₂ u ∧
    PoolComparison Q e o w₁ w₂ m₁ m₂ ∧ EndpointMoments Q e o y z w₁ w₂ m₁ m₂

/-- The measurements work on every strictly ordered triple, using the
    same coefficients throughout. No compatibility of the three points
    with a preferred direction or a prior sequence of steps is needed. -/
theorem thermal_observed_family (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a) :
    ∃ Z U N G W, ModeReading Q e o K L a b Z U N ∧
      (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
        am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
      ∀ x y z r s t, ap_value Q e o x x r → ap_value Q e o y y s → ap_value Q e o z z t →
        ro_less Q e o r s → ro_less Q e o s t → ObservedCut Q e o K L a b Z U G W x y z := by
  obtain ⟨Z,U,N,G,W,read,raw,pairs⟩ := thermal_measured_pool w k' l' ca cb nb bd low
  refine ⟨Z,U,N,G,W,read,raw,?_⟩
  intro x y z r s t xx yy zz rs st
  have total := (compact_entries w k').2.2
  obtain ⟨d,xd,_⟩ := total x
  obtain ⟨i,yi,_⟩ := total y
  obtain ⟨j,zj,_⟩ := total z
  obtain ⟨u,c,nu,uc,dc⟩ := thermal_cut_factor w k' l' xx yy rs xd yi
  obtain ⟨v,h,nv,vh,ih⟩ := thermal_cut_factor w k' l' yy zz st yi zj
  obtain ⟨w₁,w₂,m₁,m₂,p,l,g,cut,pw₁,pw₂,pm₁,pm₂,pp,wl,wg,lm,mg,cmp⟩ := pairs x u v nu nv
  exact ⟨w₁,w₂,m₁,m₂,p,l,g,thermal_cut_at w k' l' xd yi zj nu nv uc vh dc ih cut,
    pw₁,pw₂,pm₁,pm₂,pp,wl,wg,lm,mg,cmp,thermal_endpoint_moments w yy zz st pm₁ pm₂ cmp⟩

#print axioms ObservedCut
#print axioms thermal_observed_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
