import ModReturnPair

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}

/-- Lifting one reported script supplies a generator on the paired carrier. -/
theorem flag_generator (p : Repeat.Law K e f o) :
    let g := ((Repeat.criterion K).mp p).1.spine
    ∃ j, Generator (FlagPlane (Links K) e f) (east g) j := by
  intro g
  obtain ⟨r,h,_⟩ := (Repeat.criterion K).mp p
  obtain ⟨_,sc⟩ := Repeat.has_script h
  obtain ⟨⟨j,gj,_⟩,_⟩ := Driven.script_lift r.source.diagonal.tests sc
  exact ⟨j,gj⟩

/-- Every orientation on flags has graph closure. Descend each fast
    printed graph, take its meeting point and lift only that point.
    The conversion to an endpoint uses one sample at each mark. -/
theorem flag_graph (p : Repeat.Law K e f o) {j : Flag (Links K) e f}
    (gj : Generator (FlagPlane (Links K) e f) (east ((Repeat.criterion K).mp p).1.spine) j) :
    let g := ((Repeat.criterion K).mp p).1.spine
    let Q := FlagPlane (Links K) e f
    Basis.Basic Q (east g) (north g) j ∧ Flow.GraphClosed Q (east g) j := by
  intro g Q
  obtain ⟨r,h,_⟩ := (Repeat.criterion K).mp p
  have d := r.source.diagonal.tests
  have df := flag_tests d
  have m := twin_mobile df (flag_twin d)
  have turn := (generator_iff m).mp gj
  have geom := df.1.geometry
  have b : Basis.Basic Q (east g) (north g) j :=
    ⟨turn.panel,turn.panel.no_return (Polar.clean geom.spine geom.anchor),turn.turn⟩
  have mobile := on_turn m turn
  have sep := (unit_alone_iff d).mp ((germ_iff r).mp (Repeat.regular r h))
  refine ⟨b,(Continuity.graph_iff mobile turn).mpr
    ((table_limit_iff mobile turn).mpr ⟨?_,sep⟩)⟩
  intro V pr fast
  obtain ⟨U,sc,eq⟩ := Driven.script_down d gj pr fast
  obtain ⟨z,hz,_⟩ := Repeat.hits p sc
  obtain ⟨u,rfl⟩ := (flag_lift g).onto z
  exact ⟨u,Common.script_end m (Readings.printed_samples b pr) fast ((eq u).mpr hz)⟩

#print axioms flag_generator
#print axioms flag_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
