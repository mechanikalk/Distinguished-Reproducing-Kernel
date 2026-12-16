import CycleRoot
import CycleEmit

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

/-- For an adjoint pair the incidence test is exactly a return of the
    distinguished origin as the comparison label. -/
theorem edge_zero (law : ReturnsAt K e f o) (adj : Adjoint (Links K) e f u v) :
    K u v o ↔ Links K u v := by
  obtain ⟨p,anc,_,ag⟩ := Release.geometry law
  refine ⟨fun k => .inl ⟨o,e,k,law.1.1⟩,?_⟩
  intro edge
  obtain ⟨a,uu⟩ := p.product adj.radial adj.radial
  have pair := line_pair p adj.radial (adj.reverse p) uu
  have sum := (p.incidence.projective_plus p.moves _ _ _).mpr ((edge_square p anc adj uu).mp edge)
  have sq := (p.incidence.projective_times p.moves _ _ _).mpr (p.times_zero_left (zero_axis p.origin))
  exact (ag _ _ _).mpr ⟨o,⟨a,pair,sum⟩,(show Cube (Links K) e o o from ⟨o,sq,sq⟩)⟩

/-- The four powers of u visit u, the opposite unit, its adjoint v,
    and the unit. The two orientations are distinct. -/
theorem product_cycle (law : ReturnsAt K e f o) (adj : Adjoint (Links K) e f u v)
    (mul : Times (Links K) e f u v e) (zero : Plus (Links K) e f u v o) :
    ∃ a, Plus (Links K) e f e a o ∧ Times (Links K) e f u u a ∧
      Times (Links K) e f a u v ∧ Times (Links K) e f v u e ∧ u ≠ v := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  have op := Seed.moves p.incidence p.moves
  obtain ⟨a,sq,cu⟩ := turn_cube p (ab mul) (op.commute p.origin zero)
  have cv := p.incidence.projective_times p.moves
  have uu := (cv _ _ _).mp sq
  have ea := p.right_dist (op.commute p.origin zero) (ab mul) uu (p.times_zero_left adj.radial)
  exact ⟨a,ea,uu,(cv _ _ _).mp cu,ab mul,phase_distinct p anc adj mul zero⟩

/-- A three-entry test on the compact table characterizes the phase
    pair without mentioning multiplication or adjoint in the test. -/
theorem loop_iff (law : ReturnsAt K e f o) :
    (∃ a, K a e u ∧ K e a v ∧ K u v o) ↔
      Adjoint (Links K) e f u v ∧ Times (Links K) e f u v e ∧ Plus (Links K) e f u v o := by
  constructor
  · rintro ⟨_,au,av,k⟩
    have adj := flip law au av
    exact ⟨adj,root law adj ((edge_zero law adj).mp k)⟩
  rintro ⟨adj,mul,zero⟩
  obtain ⟨a,au,av⟩ := Cycle.emitted law adj mul zero
  exact ⟨a,au,av,(edge_zero law adj).mpr (orthogonal law adj mul zero)⟩

#print axioms edge_zero
#print axioms product_cycle
#print axioms loop_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle
