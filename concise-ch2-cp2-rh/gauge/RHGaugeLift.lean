import RHGaugeMetric
import RHGramRoot
import RHAutomorphyWeight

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

/-- A normalized positive representative of a chart point. -/
def GaugeUnit (Q : X → X → Prop) (e o : X) (sign : Bool) (x : X) (U : X × X) :=
  ∃ a, DiagonalRoot Q e o (hs_form Q e o sign) (e,x) a ∧
    hs_smul Q e o a U (e,x) ∧ hs_form Q e o sign U U e

theorem gauge_unit_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (xx : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d) :
    ∃ U, GaugeUnit Q e o sign x U := by
  obtain ⟨a,U,root,scale,unit⟩ :=
    gram_unit_representative (sign:=sign) (A:=(e,x)) w pin ⟨d,xx,pd⟩
  exact ⟨U,a,root,scale,unit⟩

theorem gauge_coordinate (w : rw_marked Q e o f M D P)
    (na : ¬ SameRow Q a o) (rp : Aligned Q e p)
    (ap : am_mul Q e o a p z) (jb : am_mul Q e o j b z)
    (by' : am_mul Q e o b v y) (ah : am_mul Q e o a h u) (jy : am_mul Q e o j y u) :
    am_mul Q e o p v h := by
  obtain ⟨c,pv,_⟩ := am_total w rp v
  have ac := contact_path w ap pv (am_compose w jb by' jy)
  exact am_move w pv am_refl am_refl ((am_cancel w na ac ah).mpr am_refl)

/-- R sends each normalized representative to the normalized target
    multiplied by exactly the endpoint phase of the chart factor. -/
theorem gauge_lift (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (full : hs_defined Q e R)
    (lift : ChartLift Q e o R x y j) (phase : EndpointPhase Q e o j p)
    (src : GaugeUnit Q e o sign x N) (dst : GaugeUnit Q e o sign y V)
    (move : R N H) : hs_smul Q e o p V H := by
  obtain ⟨a,ra,sN,nn⟩ := src
  obtain ⟨b,rb,sV,_⟩ := dst
  obtain ⟨unit,r,pr,rp⟩ := phase
  obtain ⟨t,rt,_⟩ := am_total w (ad_axis w rp) b
  have root := diagonal_covariance w (chart_entry w law lift lift) unit pr rp rb rt
  have eq := diagonal_unique (U:=hs_form Q e o sign) (α:=(e,x)) w (fun _ _ _ _ u v => hs_unique w u v) root ra
  have rb' := am_move w rt am_refl am_refl eq
  have ab := diagonal_live w rb
  obtain ⟨z,jb,_⟩ := am_total w (chart_factor_axis w lift) b
  have ap := am_compose w (aq_comm w rb' ab.1) rp (aq_comm w jb ab.1)
  obtain ⟨_,U,hit,jY⟩ := lift
  have ah := (hs_preserving_rigid w law full).2.2.2 _ _ _ _ a a (hs_args w nn).1
    move hit am_refl sN
  have na := (diagonal_live w ra).2
  obtain ⟨_,pc,_⟩ := unit
  have ax := am_star_axis w pc
  exact ⟨gauge_coordinate w na ax ap jb sV.1 ah.1 jY.1,
    gauge_coordinate w na ax ap jb sV.2 ah.2 jY.2⟩

#print axioms GaugeUnit
#print axioms gauge_unit_total
#print axioms gauge_coordinate
#print axioms gauge_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
