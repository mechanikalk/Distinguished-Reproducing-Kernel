import AxisGrow
import AxisPair
import AxisSelect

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


/-- The anchored test only needs to be used once, on two actual
    targets. They exist by ordinary return in every model. -/
theorem anchored_phase (r : ReturnsAt K e f o)
    (grow : ∀ S : X → Prop, Release.Batch S → S f →
      (∀ y, S y → ∃ D, Corresponds D K K ∧ Transport K D ∧ D f y) →
      ∃ M x y, Corresponds M K K ∧ Transport K M ∧ M f x ∧ M x y ∧ S y ∧
        ∀ w, S w → ¬ SameRow (Links K) x w) :
    ∃ i j, Cycle.OrthogonalOutputs K i j := by
  obtain ⟨D,y,g,t,fy,edge⟩ := opposite_target r
  have fs := Release.insert y (Release.single f)
  obtain ⟨M,x,z,m,v,fx,xz,retained,new⟩ := grow _ fs (.inl rfl) (by
    rintro u (rfl|rfl)
    · have p := r.spine
      have unit : UnitFactor (Links K) e _ e := ⟨_,adjoint_unit p,p.unit_left (.inl rfl)⟩
      obtain ⟨m,v⟩ := rotation r unit
      exact ⟨_,m,v,(rotation_mark p unit).mpr (p.incidence.mark p.origin)⟩
    exact ⟨D,g,t,fy⟩)
  change z=f ∨ z=y at retained
  have endpt : M x f ∨ M x y := by
    rcases retained with rfl|rfl
    · exact .inl xz
    exact .inr xz
  exact two_rows r g fy edge m v fx endpt (new f (.inl rfl)) (new y (.inr rfl))

/-- Recover the exact script law from ordinary return, growth of
    intermediates within the retained orbit, and the limit tests
    in all available orientations. There is no orientation premise. -/
theorem anchored_iff (r : ReturnsAt K e f o) :
    let Q := FlagPlane (Links K) e f
    let a := east r.spine
    Repeat.Law K e f o ↔
    (∀ S : X → Prop, Release.Batch S → S f →
      (∀ y, S y → ∃ D, Corresponds D K K ∧ Transport K D ∧ D f y) →
      ∃ M x y, Corresponds M K K ∧ Transport K M ∧ M f x ∧ M x y ∧ S y ∧
        ∀ w, S w → ¬ SameRow (Links K) x w) ∧
    ∀ j, Generator Q a j → Flow.GraphClosed Q a j ∧
      ∀ x y, Radial Q a x → Radial Q a y → Q x y →
        (∃ U, Flow.At Q a j U x) ∨ (∃ U, Flow.At Q a j U y) := by
  intro Q a
  constructor
  · intro p
    have grow := (growth_iff r).mpr (script_steps p)
    exact ⟨fun S fs sf => grow S fs ⟨f,sf⟩,
      fun _ g => ⟨(flag_graph p g).2,flag_coverage p g⟩⟩
  rintro ⟨grow,all⟩
  obtain ⟨i,j,orth⟩ := anchored_phase r grow
  have d := r.source.diagonal.tests
  have anc := d.1.geometry.anchor
  have phi := (phase_image_iff r.spine anc).mp ((Cycle.phase_iff r).mp ⟨j,orth⟩)
  have gen := phase_generator r.spine anc phi
  obtain ⟨k,rfl⟩ := (flag_lift r.spine).onto i
  have g := (flag_generator_iff d (flag_tests d) k).mpr gen
  exact (flag_iff r).mpr ⟨k,g,all k g⟩

#print axioms anchored_phase
#print axioms anchored_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
