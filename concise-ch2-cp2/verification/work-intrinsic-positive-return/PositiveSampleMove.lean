import OrderedEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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
open Release RayCycle RowsTurn PolarCode Ordered
open NativeIncidencePlane (Power)

/-- If two adjoint labels differ, one of three consecutive shifts
    must give different values in transposed cells. Only the six
    selected entries of the ternary graph are inspected. -/
theorem positive_sample_move (r : ReturnsAt K e f o)
    (j : Adjoint (Links K) e f x y) (ne : x≠y) :
    ∃ x y u v, K x y u ∧ K y x v ∧ u≠v := by
  obtain ⟨p,anc,_,ag⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have test {u v a b : X} (uv : Adjoint (Links K) e f u v)
      (ua : Plus (Links K) e f u e a) (vb : Plus (Links K) e f v e b) :
      (∃ x y s t, K x y s ∧ K y x t ∧ s≠t) ∨ CubeMatch (Links K) e a b := by
    obtain ⟨s,rs,ue,_⟩ := compact_value p u e
    obtain ⟨t,rt,eu,_⟩ := compact_value p e u
    rcases axis_split p rs rt with eq|diff
    · subst t
      exact .inr ⟨s,extract_cube p (p.unit_pair uv.radial) ua ue,
        extract_cube p (line_pair p (.inl rfl) uv (p.unit_left uv.1)) vb eu⟩
    exact .inl ⟨u,e,s,t,(ag _ _ _).mpr ue,(ag _ _ _).mpr eu,diff⟩
  have step {w : X} (rw : Radial (Links K) e w) := op.sum_exists p.origin rw (b:=e) (.inl rfl)
  obtain ⟨_,xa⟩ := step j.radial
  obtain ⟨_,yb⟩ := step j.1
  rcases test j xa yb with hit|one
  · exact hit
  obtain ⟨_,au⟩ := step xa.1
  obtain ⟨_,bv⟩ := step yb.1
  have ab := j.add p (adjoint_unit p) xa yb
  rcases test ab au bv with hit|two
  · exact hit
  obtain ⟨_,uw⟩ := step au.1
  obtain ⟨_,vt⟩ := step bv.1
  rcases test (ab.add p (adjoint_unit p) au bv) uw vt with hit|three
  · exact hit
  have eq := three_cubes p anc au bv uw vt one two three
  exact (ne (op.cancel p.origin (eq ▸ op.commute p.origin xa) (op.commute p.origin yb))).elim

#print axioms positive_sample_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
