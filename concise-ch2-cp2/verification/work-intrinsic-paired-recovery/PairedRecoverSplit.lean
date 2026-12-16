import PairedRecoverBuild

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

/-- One incident cell suffices to run the square argument even
    before calibration. Project it onto the chosen axis. -/
theorem pr_roots (p : Spine Q e f o) (edge : ∃ x y, Q x y) (rep : contact_repeat Q) :
    ∀ a, Radial Q e a → ∃ z, Times Q e f z z a := by
  obtain ⟨s,hit,ss⟩ := prc_edge_fixed p edge
  intro a ra
  rcases p.split ra with zero|na
  · obtain rfl := p.pin zero
    exact ⟨_,p.times_zero_left ra⟩
  obtain ⟨u,ru,_,au,_,_⟩ := p.two_sided_inverse ra na
  obtain ⟨t,us⟩ := p.product ru ss.1
  obtain ⟨v,at'⟩ := p.product ra (product_axis us)
  have vs := p.mul_assoc au us (p.unit_left ss.1) at'
  obtain ⟨b,tb⟩ := adjoint_exists p (product_axis us)
  have ab := (pair_hit p (line_pair p ra (tb.reverse p) at')).mpr (vs ▸ hit)
  obtain ⟨_,d,ea⟩ := p.moves.dilations a ra
  obtain ⟨_,_,_,g,ez,zw,wt⟩ := rep _ d _ _ _ ea ab
  exact ⟨_,contact_square p ra ab g ez zw wt⟩

/-- The paired test is exactly as strong here as joint commutation
    and incidence repetition, even on an unnormalized pencil. -/
theorem pr_split (p : Spine Q e f o) (edge : ∃ x y, Q x y)
    (free : ∀ x, Radial Q e x → ¬ Q x x) :
    pr_repeat Q e ↔ Commute Q ∧ contact_repeat Q := by
  refine ⟨fun h => ⟨pr_commute p h,pr_local p h⟩,?_⟩
  rintro ⟨com,rep⟩
  obtain ⟨b,_,hit⟩ := prc_contact_axis p ((commute_abelian p).mp com)
    (pr_roots p edge rep) edge free
  obtain ⟨a,c,q,anc,_⟩ := contact_direction p hit
  have st := start_iff.mpr ((commute_presents q).mpr ⟨anc,com⟩)
  obtain ⟨_,eq,r,h,_⟩ := contact_construct st rep
  exact pr_unmarked_test r eq h p.unit

#print axioms pr_roots
#print axioms pr_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
