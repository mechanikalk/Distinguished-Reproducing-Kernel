import RHMeasuredMinor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p q a b c : X}

/-- Three compact radial measurements determine twice the real part
    of the pairing, including for points outside the negative ball. -/
def RealTrace (Q : X → X → Prop) (e o p q c : X) : Prop :=
  ∃ n m x d u, IntrinsicSum Q q x p ∧ RadialGram Q e o true p o n ∧
    RadialGram Q e o true q o m ∧ RadialGram Q e o true x o d ∧
    IntrinsicSum Q n m u ∧ IntrinsicSum Q c d u

theorem real_trace_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pq : ap_value Q e o p q a) (qp : ap_value Q e o q p b) :
    RealTrace Q e o p q c ↔ IntrinsicSum Q a b c := by
  have group := an_group w
  constructor
  · rintro ⟨n,m,x,d,u,qx,pn,qm,xd,sum,cd⟩
    obtain ⟨_,ab⟩ := group.reversible.toProbeSum.total a b
    have gap := plane_gap w ((compact_diagonal w pin).mp pn) ((compact_diagonal w pin).mp qm)
      qx ((compact_diagonal w pin).mp xd) pq qp sum ab
    have eq := group.cancel (an_swap w gap) (an_swap w cd) am_refl
    exact (ag_rows w am_refl am_refl eq).mp ab
  intro ab
  obtain ⟨n,pn,_⟩ := ap_total w p p
  obtain ⟨m,qm,_⟩ := ap_total w q q
  obtain ⟨x,d,qx,xd,_⟩ := plane_distance w p q
  obtain ⟨u,sum⟩ := group.reversible.toProbeSum.total n m
  exact ⟨n,m,x,d,u,qx,(compact_diagonal w pin).mpr pn,(compact_diagonal w pin).mpr qm,
    (compact_diagonal w pin).mpr xd,sum,plane_gap w pn qm qx xd pq qp sum ab⟩

#print axioms RealTrace
#print axioms real_trace_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
