import RRProbeStar
import RRTurnChart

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

/-- The scalar comparison meets the actual chart responses. The two
    transverse factors are 2s and 2t, so the very same multiplier
    compares them. The determinant comparison uses its cube. -/
def RRProbeChart (Q : X → X → Prop) (e o f s t : X) : Prop :=
  ∃ d u a b, IntrinsicSum Q t d s ∧ IntrinsicSum Q d u o ∧
    IntrinsicSum Q e d a ∧ IntrinsicSum Q b d e ∧
    IntrinsicSum Q s s a ∧ IntrinsicSum Q t t b ∧
    RRResponse Q e o f true d a ∧ RRResponse Q e o f false d b ∧
    (∀ r, RRMultiplier Q e o s t r ↔ am_mul Q e o r a b) ∧
    (∀ r, RRMultiplier Q e o s t r → ∃ c x y, hs_cube Q e o r c ∧
      PlaneDet Q e o f (ChartBack Q e o true d e) x ∧
      PlaneDet Q e o f (ChartBack Q e o false d e) y ∧ am_mul Q e o c x y)

theorem rr_probe_chart (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e) : RRProbeChart Q e o f s t := by
  have g := an_group w
  have rt := az_diff_axis w rs am_unit st
  obtain ⟨d,td⟩ := g.reversible.onto t s
  obtain ⟨u,a,b,du,ea,eb,plus,minus⟩ := rr_two_signs w (az_diff_axis w rt rs td)
  have be := ro_back w eb (an_swap w du)
  obtain ⟨m,tm⟩ := g.reversible.toProbeSum.total t t
  have me := defect_assoc w tm td (an_swap w st)
  have mb := g.cancel (an_swap w me) (an_swap w be) am_refl
  have tb := (ag_rows w am_refl am_refl mb).mp tm
  refine ⟨d,u,a,b,td,du,ea,be,az_rotate w st td ea,tb,plus,minus,?_,?_⟩
  · intro r
    apply Iff.trans (rr_multiplier w rs rt)
    exact ⟨fun mul => (rr_probe_signed w st td ea be (ad_axis w mul)).mpr mul,
      fun ab => (rr_probe_signed w st td ea be (ad_axis w ab)).mp ab⟩
  intro r h
  obtain ⟨_,c,x,y,rc,ax,bys,cy⟩ :=
    rr_probe_signed_cube w rs st td ea be ((rr_multiplier w rs rt).mp h)
  exact ⟨c,x,y,rc,(plus.2.2.2.1 x).mpr ax,(minus.2.2.2.1 y).mpr bys,cy⟩

/-- The ambiguity already occurs in the actual two signed chart
    determinants. They coincide on a distinct critical pair, although
    their transverse factors disagree and the common unit test fails. -/
def RRProbeAreaLoss (Q : X → X → Prop) (e o f : X) : Prop :=
  ∃ s t d a b x, SixthPair Q e o s t ∧ Critical Q e o s ∧
    IntrinsicSum Q t d s ∧ IntrinsicSum Q s s a ∧ IntrinsicSum Q t t b ∧
    RRResponse Q e o f true d a ∧ RRResponse Q e o f false d b ∧
    ¬ SameRow Q a b ∧ PlaneDet Q e o f (ChartBack Q e o true d e) x ∧
    PlaneDet Q e o f (ChartBack Q e o false d e) x ∧ ¬ RRShared Q e o s t e e

theorem rr_probe_area_loss (w : rw_marked Q e o f M D P) : RRProbeAreaLoss Q e o f := by
  obtain ⟨s,t,r,_,_,_,_,_,pair,ne,_,_,mul,_,cube,_,crit,_⟩ := rr_probe_six w
  have rs := ad_axis w pair.2.2
  have st := pair.2.1
  obtain ⟨d,_,a,b,td,_,ea,be,sa,tb,plus,minus,_,_⟩ := rr_probe_chart w rs st
  obtain ⟨ab,_⟩ := rr_probe_signed_cube w rs st td ea be mul
  have ra := an_sum_axis w rs rs sa
  obtain ⟨j,aj,_⟩ := am_total w ra a
  obtain ⟨x,ax,_⟩ := am_total w ra j
  have xx : hs_cube Q e o a x := ⟨j,aj,ax⟩
  have bx := hs_cube_product w cube xx ab am_one_left
  exact ⟨s,t,d,a,b,x,pair,crit,td,sa,tb,plus,minus,fun same =>
    ne (ri_half_unique w sa tb same),(plus.2.2.2.1 x).mpr xx,
    (minus.2.2.2.1 x).mpr bx,fun h => ne ((rr_probe_unit w rs st).mp h)⟩

#print axioms RRProbeChart
#print axioms rr_probe_chart
#print axioms RRProbeAreaLoss
#print axioms rr_probe_area_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

