import AxisBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


theorem steps_mirrors (r : ReturnsAt K e f o) :
    (∀ D, Corresponds D K K → Transport K D →
      ∃ M, Corresponds M K K ∧ Transport K M ∧ ∀ x y, D x y → ∃ z, M x z ∧ M z y) ↔
    (∀ D, Corresponds D K K → Crosses K D →
      ∃ M x y, Corresponds M K K ∧ Transport K M ∧ M f x ∧ D x y ∧ SameRow (Links K) x y) := by
  obtain ⟨_,_,ab,_⟩ := Release.geometry r
  refine (steps_iff r).trans (Iff.trans ?_ (mirrors_iff r).symm)
  constructor
  · intro roots c hc
    obtain ⟨b,⟨u,bu,unit⟩,bb⟩ := roots c hc
    exact ⟨b,u,bu,unit,(half_iff r.spine ab unit).mpr bb⟩
  intro half c hc
  obtain ⟨b,u,bu,unit,uc⟩ := half c hc
  exact ⟨b,⟨u,bu,unit⟩,(half_iff r.spine ab unit).mp uc⟩

/-- The ability to repeat every symmetry by two identical transitions
    is a condition on K alone. It supplies both the full norm test
    and the opposite pair without a generator or marked script. -/
theorem steps_selection (r : ReturnsAt K e f o) :
    (∀ D, Corresponds D K K → Transport K D →
      ∃ M, Corresponds M K K ∧ Transport K M ∧ ∀ x y, D x y → ∃ z, M x z ∧ M z y) ↔
    FixedRoots (Links K) e f ∧ ∃ i j, Cycle.OrthogonalOutputs K i j := by
  obtain ⟨p,_,ab,_⟩ := Release.geometry r
  refine (steps_mirrors r).trans ((mirrors_iff r).trans ?_)
  constructor
  · intro half
    obtain ⟨i,phi⟩ := phase_of_halves p half
    obtain ⟨j,adj,mul,zero⟩ := phi
    exact ⟨norms_of_halves p ab half,i,j,(Cycle.output_iff r).mpr ⟨adj,mul,zero⟩⟩
  rintro ⟨roots,i,j,orth⟩
  obtain ⟨adj,mul,zero⟩ := (Cycle.output_iff r).mp orth
  exact halves_of_chord p ab roots ⟨i,j,adj,mul,zero⟩

theorem script_steps (p : Repeat.Law K e f o) :
    ∀ D, Corresponds D K K → Transport K D →
      ∃ M, Corresponds M K K ∧ Transport K M ∧ ∀ x y, D x y → ∃ z, M x z ∧ M z y := by
  obtain ⟨r,h,_⟩ := (Repeat.criterion K).mp p
  exact (steps_selection r).mpr ⟨script_roots p,(Cycle.roots r).mpr (Repeat.roots r h)⟩

theorem star_from_steps (r : ReturnsAt K e f o)
    (steps : ∀ D, Corresponds D K K → Transport K D →
      ∃ M, Corresponds M K K ∧ Transport K M ∧ ∀ x y, D x y → ∃ z, M x z ∧ M z y) :
    ∃ i j, Projective.star (Links K) e i j ∧ Links K i j := by
  obtain ⟨i,j,orth⟩ := ((steps_selection r).mp steps).2
  have d := r.source.diagonal.tests
  have geom := d.1.geometry
  have phase := (Cycle.phase_iff r).mp ⟨j,orth⟩
  exact ⟨i,(generator_edge d).mp (phase_generator r.spine geom.anchor
    ((phase_image_iff r.spine geom.anchor).mp phase))⟩

#print axioms steps_mirrors
#print axioms steps_selection
#print axioms script_steps
#print axioms star_from_steps
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
