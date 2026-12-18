import RHChartDomain
import RHAutomorphyCubic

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- The same two lift factors transport every mixed pair, including zero.
    Only these two images of the homogeneous action are used. -/
theorem chart_entry (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R)
    (one : ChartLift Q e o R x u i) (two : ChartLift Q e o R y v j) :
    CarriesEntry Q e o (fun a b => hs_pair Q e o sign e a e b)
      (fun a b => hs_pair Q e o sign e a e b) x y u v i j := by
  intro b uv
  obtain ⟨_,U,h,s⟩ := one
  obtain ⟨_,V,g,t⟩ := two
  obtain ⟨q,_,jq,_⟩ := am_star_total w (ad_axis w t.1)
  obtain ⟨l,iq,_⟩ := am_total w (ad_axis w s.1) q
  obtain ⟨a,lb,pair⟩ := gram_factor (A₁:=(e,u)) (A₃:=(e,v)) w uv s t jq iq
  exact ⟨a,(law h g a).mpr pair,q,l,jq,iq,lb⟩

/-- If the reciprocal is defined on the source pair then its image exists,
    with the same endpoint factors in the reversed transport direction. -/
theorem inverse_entry (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o false R)
    (one : ChartLift Q e o R x u i) (two : ChartLift Q e o R y v j) :
    CarriesEntry Q e o (InverseEntry Q e o) (InverseEntry Q e o) u v x y i j := by
  rintro b ⟨s,xy,sb⟩
  obtain ⟨d,uv⟩ := hs_total w false am_unit am_unit u v
  obtain ⟨t,ht,q,l,jq,iq,ld⟩ := chart_entry w law one two d uv
  have tb := am_move w sb (hs_unique w xy ht) am_refl am_refl
  obtain ⟨a,lb,_⟩ := am_total w (ad_axis w ld) b
  obtain ⟨_,da,_⟩ := am_total w (hs_axis w uv) a
  have eq := am_assoc w (aq_comm w ld (hs_axis w uv)) lb tb da
  exact ⟨a,⟨d,uv,am_move w da am_refl am_refl (am_rev eq)⟩,q,l,jq,iq,lb⟩

theorem chart_compact (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (law : hs_preserves Q e o true R)
    (one : ChartLift Q e o R x u i) (two : ChartLift Q e o R y v j) :
    EndpointWeights Q e o (fun a b => hs_pair Q e o true e a e b)
      (fun a b => hs_pair Q e o true e a e b) x y u v i j ∧
    CubicCovariance Q e o K x y u v i j := by
  have weights := endpoint_weights w pin (chart_factor_axis w one) one.1 (chart_factor_axis w two)
    two.1 (chart_entry w law one one) (chart_entry w law two two) (chart_entry w law one two)
  exact ⟨weights,compact_cubic w k' weights⟩

/-- The two original ball conditions suffice. Preservation transports the
    chart domain to both images before specializing to the partner table. -/
theorem chart_partner (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : hs_preserves Q e o false R)
    (one : ChartLift Q e o R x u i) (two : ChartLift Q e o R y v j)
    (bx : rball Q e o x) (by' : rball Q e o y) :
    EndpointWeights Q e o (InverseEntry Q e o) (InverseEntry Q e o) u v x y i j ∧
    CubicCovariance Q e o L u v x y i j := by
  have weights := endpoint_weights w pin (chart_factor_axis w one) one.1 (chart_factor_axis w two)
    two.1 (inverse_entry w law one one) (inverse_entry w law two two) (inverse_entry w law one two)
  exact ⟨weights,partner_cubic w l' bx by' ((ball_lift_iff w law one).mp bx)
    ((ball_lift_iff w law two).mp by') weights⟩

#print axioms chart_entry
#print axioms inverse_entry
#print axioms chart_compact
#print axioms chart_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
