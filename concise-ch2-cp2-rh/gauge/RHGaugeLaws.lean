import RHGaugeRate
import RHPolarConnection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N T U V W Y Z : X × X}
variable {R S : (X × X) → (X × X) → Prop}

/-- The normalized representative, connection and curvature are
    compared for the same transformation and the same chart factor. -/
def GaugeLaws (Q : X → X → Prop) (e o : X) :=
  ∀ sign R x y j, hs_preserves Q e o sign R → hs_defined Q e R →
    ChartLift Q e o R x y j → (sign = false → rball Q e o x) →
    ∃ p, EndpointPhase Q e o j p ∧ (∀ z, EndpointPhase Q e o j z → z = p) ∧
      (∃ N V H, GaugeUnit Q e o sign x N ∧ GaugeUnit Q e o sign y V ∧
        R N H ∧ hs_smul Q e o p V H) ∧
      (∀ N V H, GaugeUnit Q e o sign x N → GaugeUnit Q e o sign y V →
        R N H → hs_smul Q e o p V H) ∧
      (∀ u, ∃ v k, GaugeStep Q e o R y j u v k ∧
        ∀ z l, GaugeStep Q e o R y j u z l → SameRow Q k l ∧ SameRow Q v z) ∧
      ∀ u v k, GaugeStep Q e o R y j u v k →
        (∃ t r s, GaugePhaseRate Q e o j k p t ∧
          (∀ z, GaugePhaseRate Q e o j k p z → z = t) ∧
          PolarConnection Q e o sign x u r ∧ PolarConnection Q e o sign y v s ∧
          IntrinsicSum Q t s r) ∧
        (∀ t r s, GaugePhaseRate Q e o j k p t →
          PolarConnection Q e o sign x u r → PolarConnection Q e o sign y v s →
          IntrinsicSum Q t s r) ∧
        ∀ a b h, GaugeStep Q e o R y j a b h →
          (∀ r s, TangentPair Q e o sign x x u a r → TangentPair Q e o sign y y v b s → r = s) ∧
          (∃ c, PolarConnectionCurvature Q e o sign x u a c ∧
            PolarConnectionCurvature Q e o sign y v b c) ∧
          ∀ r s, PolarConnectionCurvature Q e o sign x u a r →
            PolarConnectionCurvature Q e o sign y v b s → r = s

theorem gauge_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    GaugeLaws Q e o := by
  intro sign R x y j law full lift domain
  obtain ⟨d,xx⟩ := hs_total w sign am_unit am_unit x x
  obtain ⟨g,yy⟩ := hs_total w sign am_unit am_unit y y
  have pos : ro_positive Q e o d ∧ ro_positive Q e o g := by
    cases sign with
    | true => exact ⟨compact_positive w xx,compact_positive w yy⟩
    | false => exact ⟨(hs_ball w xx).mp (domain rfl),
        (hs_ball w yy).mp ((ball_lift_iff w law lift).mp (domain rfl))⟩
  obtain ⟨p,phase,unique⟩ := endpoint_phase w pin (chart_factor_axis w lift) lift.1
  refine ⟨p,phase,unique,?_,fun _ _ _ => gauge_lift w law full lift phase,?_,?_⟩
  · obtain ⟨N,src⟩ := gauge_unit_total w pin xx pos.1
    obtain ⟨V,dst⟩ := gauge_unit_total w pin yy pos.2
    obtain ⟨_,_,_,nn⟩ := id src
    obtain ⟨H,move⟩ := full N (hs_args w nn).1
    exact ⟨N,V,H,src,dst,move,gauge_lift w law full lift phase src dst move⟩
  · intro u
    obtain ⟨v,k,step⟩ := gauge_step_total w law full lift u
    exact ⟨v,k,step,fun _ _ => gauge_step_unique w law full lift step⟩
  intro u v k step
  refine ⟨?_,fun _ _ _ => gauge_change w pin law full lift step xx pos.1 yy pos.2 phase,?_⟩
  · obtain ⟨t,rate,only⟩ := gauge_rate_total w pin lift step phase
    obtain ⟨r,src⟩ := polar_connection_total w pin xx pos.1 u
    obtain ⟨s,dst⟩ := polar_connection_total w pin yy pos.2 v
    exact ⟨t,r,s,rate,only,src,dst,
      gauge_change w pin law full lift step xx pos.1 yy pos.2 phase rate src dst⟩
  intro a b h other
  have curv := fun {r s} => gauge_curvature (r:=r) (s:=s) w pin law full lift step other xx pos.1 yy pos.2
  refine ⟨?_,?_,fun _ _ => curv⟩
  · intro r s src dst
    obtain ⟨i,ri⟩ := hs_sign_total w sign r
    obtain ⟨t,st⟩ := hs_sign_total w sign s
    have eq := gauge_metric w law full lift step other xx pos.1 yy pos.2 src dst ri st
    apply pin (rw_exact pin (tangent_axis w dst))
    cases sign with
    | true => exact am_trans ri (am_trans eq (am_rev st))
    | false =>
      exact (an_group w).cancel ((ag_rows w eq am_refl am_refl).mp (an_swap w ri)) (an_swap w st) am_refl
  obtain ⟨r,src⟩ := polar_connection_curvature_total w xx pos.1 u a
  obtain ⟨s,dst⟩ := polar_connection_curvature_total w yy pos.2 v b
  exact ⟨s,curv src dst ▸ src,dst⟩

theorem gauge_return (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧ hs_member K L (GaugeLaws Q e o) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact ⟨e,o,K,L,s,ra_origin w,(hs_member_rule s _).mp (gauge_laws w pin)⟩

#print axioms GaugeLaws
#print axioms gauge_laws
#print axioms gauge_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
