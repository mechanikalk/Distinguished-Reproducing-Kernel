import RHGaugeHamiltonBall

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {sign : Bool}
variable {U V W Z : X × X}
variable {A : (X × X) → (X × X) → Prop}

/-- CDI 93 with the sign determined by the recovered metric. The
    unsigned identity holds on the compact chart. On the ball one
    must reverse the Hamiltonian sign for the same convention. -/
def GaugeHamiltonLaws (Q : X → X → Prop) (e o : X) :=
  (∃ i, Turn Q e o i) ∧
  (∀ sign i A x j, Turn Q e o i → (sign = false → rball Q e o x) →
    hs_defined Q e A → (∀ U V, A U V → Aligned Q e V.1) → GaugeSkew Q e o sign A →
      (∃ u m p v, GaugeHamiltonJet Q e o sign i A x u j m p ∧
        GaugeMoment Q e o sign i A (e,x) m ∧
        PolarConnectionOmega Q e o sign x u j i v ∧ hs_sign Q o sign v p) ∧
      ∀ u m p v, GaugeHamiltonJet Q e o sign i A x u j m p →
        PolarConnectionOmega Q e o sign x u j i v → hs_sign Q o sign v p) ∧
  hs_defined Q e (GaugeHamiltonBoost Q e o) ∧
  (∀ U V, GaugeHamiltonBoost Q e o U V → Aligned Q e V.1) ∧
  GaugeSkew Q e o false (GaugeHamiltonBoost Q e o) ∧
  ∀ i, Turn Q e o i →
    ∃ m p v, GaugeHamiltonJet Q e o false i (GaugeHamiltonBoost Q e o) o e i m p ∧
      GaugeMoment Q e o false i (GaugeHamiltonBoost Q e o) (e,o) m ∧
      PolarConnectionOmega Q e o false o e i i v ∧ IntrinsicSum Q e e v ∧
      IntrinsicSum Q v p o ∧ ¬ SameRow Q v p

theorem gauge_hamilton_laws (w : rw_marked Q e o f M D P) : GaugeHamiltonLaws Q e o := by
  obtain ⟨total,aligned,skew⟩ := gauge_hamilton_boost w
  refine ⟨turn_exists w,?_,total,aligned,skew,fun _ hi => gauge_hamilton_ball w hi⟩
  intro sign i A x j hi domain all out sk
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x x
  have pd : ro_positive Q e o d := by
    cases sign with
    | true => exact compact_positive w base
    | false => exact (hs_ball w base).mp (domain rfl)
  obtain ⟨u,m,p,jet⟩ := gauge_hamilton_total w hi base pd all out j
  obtain ⟨v,_,omega,_⟩ := polar_connection_omega_total w base pd u j hi
  exact ⟨⟨u,m,p,v,jet,gauge_hamilton_moment w jet,omega,gauge_hamilton_identity w sk jet omega⟩,
    fun _ _ _ _ jet' omega' => gauge_hamilton_identity w sk jet' omega'⟩

theorem gauge_hamilton_return (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧ GaugeHamiltonLaws Q e o ∧
      hs_member K L (GaugeHamiltonLaws Q e o) := by
  obtain ⟨e,K,L,s,_⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have laws := gauge_hamilton_laws w
  exact ⟨e,o,K,L,s,ra_origin w,laws,(hs_member_rule s _).mp laws⟩

theorem gauge_hamilton_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧ GaugeHamiltonLaws Q e o ∧
      hs_member K L (GaugeHamiltonLaws Q e o) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,gauge_hamilton_return h⟩

#print axioms GaugeHamiltonLaws
#print axioms gauge_hamilton_laws
#print axioms gauge_hamilton_return
#print axioms gauge_hamilton_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
