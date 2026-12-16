import RayAxes
import RowsOther
import RowsTurnSelection

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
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
open Release RayCycle RowsTurn

/-- A pole of the reciprocal comparison is exactly a unit intercept.
    The test on the right uses only compact zero observations. -/
theorem rows_pole (r : ReturnsAt K e f o) :
    Dual (Links K) e false x y o ↔ Intercept (fun a b => K a b o) e f o x y o e e := by
  have eq : Equivalent (Links K) (fun a b => K a b o) := fun _ _ => (compact_link r).symm
  obtain ⟨p,anc,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  obtain ⟨u,xu⟩ := Cycle.plane_total p x
  obtain ⟨v,vy⟩ := Cycle.plane_onto p y
  obtain ⟨a,_,av,_⟩ := pair_value p u v
  obtain ⟨b,_,bx,_⟩ := pair_value p x y
  have neg := Cycle.plane_skew p xu vy av bx
  refine (transpose_pole r xu vy).symm.trans ((compact_link r).trans ((pair_hit p av).trans
    ((anchor_edge p.incidence p.moves anc av.1).trans ?_)))
  refine Iff.trans ?_ ((eq.pairing e x y e).trans (rows_cut_pair (spine_under eq p)).symm)
  constructor
  · rintro ⟨z,oz,ea⟩
    obtain rfl := p.pin oz
    exact op.cancel p.origin neg (op.commute p.origin ea) ▸ bx
  intro xy
  obtain rfl := pair_unique p bx xy
  exact ⟨o,p.origin,op.commute p.origin neg⟩

theorem rows_axes (r : ReturnsAt K e f o) (x u : X) :
    let Q := fun a b => K a b o
    (Cycle.Exchange (Links K) e f x u ↔ ∀ a b, Grid Q e f o a b →
      (Q u a ↔ Q x b) ∧ (Q u b ↔ Q x a)) ∧
    (Cycle.Plane (Links K) e f o x u ↔ ∀ a b, Grid Q e f o a b →
      (Q u a ↔ Intercept Q e f o x b o e e) ∧ (Q u b ↔ Q x a)) := by
  intro Q
  have eq : Equivalent (Links K) Q := fun _ _ => (compact_link r).symm
  have g (a b : X) : Grid (Links K) e f o a b ↔ Grid Q e f o a b := change_grid eq o a b
  refine ⟨(self_axes r).trans ?_,(skew_axes r).trans ?_⟩
  · exact ⟨fun s a b k => s a b ((g a b).mpr k),fun s a b k => s a b ((g a b).mp k)⟩
  constructor
  · intro s a b k
    obtain ⟨left,right⟩ := s a b ((g a b).mpr k)
    exact ⟨left.trans (rows_pole r),right⟩
  intro s a b k
  obtain ⟨left,right⟩ := s a b ((g a b).mp k)
  exact ⟨left.trans (rows_pole r).symm,right⟩

theorem rows_orthogonal (r : ReturnsAt K e f o) :
    Intercept (fun a b => K a b o) e f o x y o e o ↔ Projective.pairing (Links K) e x y o := by
  have eq : Equivalent (Links K) (fun a b => K a b o) := fun _ _ => (compact_link r).symm
  exact (rows_cut_pair (spine_under eq r.spine)).trans (eq.pairing e x y o).symm

#print axioms rows_pole
#print axioms rows_axes
#print axioms rows_orthogonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
