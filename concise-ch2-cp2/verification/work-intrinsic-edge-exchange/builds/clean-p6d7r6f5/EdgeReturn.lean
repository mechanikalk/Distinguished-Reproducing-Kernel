import EdgePin
import EdgeExchange
import EdgeAxis

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

theorem rebuild (h : Reports K e o) (g : OrbitEquation K e f o)
    (t : LocalEdges K e f) : ReturnsAt K e f o := by
  obtain ⟨ho,c,cov,a,_⟩ := report_facts h
  have eq : PathEquation K e f o (JointStop K e f o) := g
  have s := eq.productive.mp c.populated
  have axis := cov.axis_of_distinct (EdgeTest.distinct h eq)
  have sw := (local_iff h g).mp t
  exact ⟨⟨s.constant_any ho a (fun x y z => (eq.read x y z).mpr),ho,axis,a,
    sw.lift eq (c.addresses eq)⟩,g⟩

theorem paired (r : ReturnsAt K e f o) (m : Movable K e U) : MotionTest.Trace (Links K) e U := by
  obtain ⟨⟨phase,fast⟩,Z,init,next,emit,axis,moves,test⟩ := m
  obtain ⟨mate,u⟩ := moves _ (SymmetryTest.mirror_graph r).1
  have d := r.source.diagonal.tests
  exact ⟨phase,fast,Z,init,next,emit,mate,fun z => (projective_star_iff r.spine).mpr
    ((conjugate_iff r.spine d.1.geometry.anchor).mpr (Twin.axis r.spine (u z) (axis z))),test⟩

theorem old_focus (r : ReturnsAt K e f o) (h : Reports K e o) : Focus K e o := by
  intro x
  obtain ⟨v,D,t,m,a,U,s,q⟩ := h x
  exact ⟨v,D,(r.coupled_iff D).mpr t,m,a,U,paired r s,q⟩

theorem movable (r : ReturnsAt K e f o) (p : ActionFrame.Focus K e o) (tr : MotionTest.Trace (Links K) e U) : Movable K e U := by
  obtain ⟨ph,fast,Z,init,next,emit,mate,pair,q⟩ := tr
  exact ⟨⟨ph,fast⟩,Z,init,next,emit,fun z => (pair z).1,move_emissions r p pair,q⟩

theorem from_focus (r : ReturnsAt K e f o) (p : ActionFrame.Focus K e o) : Reports K e o := by
  intro x
  obtain ⟨v,D,t,m,a,U,s,q⟩ := p x
  exact ⟨v,D,(r.coupled_iff D).mp t,m,a,U,movable r p s,q⟩

theorem prior_iff (g : OrbitEquation K e f o) :
    Reports K e o ∧ LocalEdges K e f ↔ Focus K e o ∧ RawSwap K e f := by
  constructor
  · rintro ⟨h,t⟩
    exact ⟨old_focus (rebuild h g t) h,(local_iff h g).mp t⟩
  rintro ⟨p,s⟩
  exact ⟨from_focus (ActionFrame.local_return p s g) p,(local_of_swap s).2⟩

#print axioms prior_iff
#print axioms rebuild
#print axioms paired
#print axioms old_focus
#print axioms movable
#print axioms from_focus

end EdgeTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
