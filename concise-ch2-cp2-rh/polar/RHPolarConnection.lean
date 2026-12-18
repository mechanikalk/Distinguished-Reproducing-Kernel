import RHPolarConnectionOmega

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

/-- CDI 51 and 52 in first-order coefficient calculus. On the compact
    chart and on the partner ball, each direction gives a unique skew
    connection coefficient. Its exterior derivative is unique and
    agrees with ε i ω for every recovered quarter-turn. -/
def PolarConnectionLaws (Q : X → X → Prop) (e o : X) :=
  (∃ i, Turn Q e o i) ∧
  ∀ sign x u, (sign = false → rball Q e o x) →
    (∃ p q, PolarConnection Q e o sign x u p ∧ am_star Q e o p q ∧
      IntrinsicSum Q p q o ∧ (∀ z, PolarConnection Q e o sign x u z → z = p) ∧
      ∃ d a b n c, hs_pair Q e o sign e x e x d ∧ ro_positive Q e o d ∧
        SignedProbe Q e o sign x u a ∧ SignedProbe Q e o sign u x b ∧
        am_mul Q e o d p n ∧ IntrinsicSum Q n n c ∧ IntrinsicSum Q b c a) ∧
    (∀ p q, PolarConnectionLog Q e o sign x u q →
      (PolarConnection Q e o sign x u p ↔ PolarConnectionPart Q e o q p)) ∧
    ∀ j, ∃ z, PolarConnectionCurvature Q e o sign x u j z ∧
      (∀ t, PolarConnectionCurvature Q e o sign x u j t → t = z) ∧
      (∀ i, Turn Q e o i → ∃ y v, PolarConnectionOmega Q e o sign x u j i y ∧
        am_mul Q e o i y v) ∧
      ∀ i y v, PolarConnectionOmega Q e o sign x u j i y → am_mul Q e o i y v →
        hs_sign Q o sign v z

theorem polar_connection_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    PolarConnectionLaws Q e o := by
  refine ⟨turn_exists w,?_⟩
  intro sign x u domain
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x x
  have pd : ro_positive Q e o d := by
    cases sign with
    | true => exact compact_positive w base
    | false => exact (hs_ball w base).mp (domain rfl)
  refine ⟨?_,fun _ _ h => polar_connection_log w pin h,?_⟩
  · obtain ⟨p,h⟩ := polar_connection_total w pin base pd u
    obtain ⟨q,_,pq,_⟩ := am_star_total w (polar_connection_domain w base h).2
    obtain ⟨a,ua⟩ := signed_total w sign x u
    obtain ⟨b,ub⟩ := signed_total w sign u x
    obtain ⟨n,dp,_⟩ := am_total w (hs_axis w base) p
    obtain ⟨c,nn⟩ := (an_group w).reversible.toProbeSum.total n n
    exact ⟨p,q,h,pq,polar_connection_skew w h pq,fun _ g => polar_connection_unique w pin g h,
      d,a,b,n,c,base,pd,ua,ub,dp,nn,polar_connection_formula w base h ua ub dp nn⟩
  intro j
  obtain ⟨z,h⟩ := polar_connection_curvature_total w base pd u j
  exact ⟨z,h,fun _ g => polar_connection_curvature_unique w pin base pd g h,
    fun _ hi => polar_connection_omega_total w base pd u j hi,
    fun _ _ _ omega iy => polar_connection_curvature w h omega iy⟩

theorem polar_connection_return (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧ PolarConnectionLaws Q e o ∧
      hs_member K L (PolarConnectionLaws Q e o) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have laws := polar_connection_laws w pin
  exact ⟨e,o,K,L,s,ra_origin w,laws,(hs_member_rule s _).mp laws⟩

theorem polar_connection_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧ PolarConnectionLaws Q e o ∧
      hs_member K L (PolarConnectionLaws Q e o) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,polar_connection_return h⟩

#print axioms PolarConnectionLaws
#print axioms polar_connection_laws
#print axioms polar_connection_return
#print axioms polar_connection_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
