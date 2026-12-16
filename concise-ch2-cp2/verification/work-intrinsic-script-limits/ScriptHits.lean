import ScriptRoots

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}

/-- Reprint all other scripts at one flag orientation. -/
theorem hits_of_flag (r : ReturnsAt K e f o) {j : Flag (Links K) e f}
    (gj : Generator (FlagPlane (Links K) e f) (east r.spine) j)
    (closed : Flow.GraphClosed (FlagPlane (Links K) e f) (east r.spine) j) :
    ∀ U, Driven.Script (Links K) e U →
      ∃ z, Intersects (Links K) e U z ∧ ∀ y, Intersects (Links K) e U y → y=z := by
  have d := r.source.diagonal.tests
  have df := flag_tests d
  have m := twin_mobile df (flag_twin d)
  have turn := (generator_iff m).mp gj
  have b := on_turn m turn
  have sep := ((table_limit_iff b turn).mp ((Continuity.graph_iff b turn).mp closed)).2
  have l := flag_lift r.spine
  intro U sc
  obtain ⟨⟨k,gk,pr⟩,fast,eq⟩ := Driven.script_lift d sc
  have graph := orient_printed ((generator_iff m).mp gk) turn pr
  obtain ⟨z,lim⟩ := closed.finish graph fast
  have basic := turn.basic (Basis.select_limits ((Continuity.graph_iff b turn).mp closed))
  have hit := Repeat.samples_intersection b (Readings.printed_samples basic graph) fast lim
  have unique := (Common.flag_hit df m sep gj graph fast hit).2
  refine ⟨z.point,(eq z).mp hit,?_⟩
  intro y hy
  obtain ⟨v,rfl⟩ := l.onto y
  exact congrArg Flag.point (unique v ((eq v).mpr hy))

theorem edges_of_flag (r : ReturnsAt K e f o) {j : Flag (Links K) e f}
    (gj : Generator (FlagPlane (Links K) e f) (east r.spine) j)
    (cover : let Q := FlagPlane (Links K) e f
             let a := east r.spine
             ∀ x y, Radial Q a x → Radial Q a y → Q x y →
               (∃ U, Flow.At Q a j U x) ∨ (∃ U, Flow.At Q a j U y)) :
    ∀ x y, Radial (Links K) e x → Radial (Links K) e y → Links K x y →
      ∃ U, Driven.Script (Links K) e U ∧
        (Intersects (Links K) e U x ∨ Intersects (Links K) e U y) := by
  have d := r.source.diagonal.tests
  have df := flag_tests d
  have m := twin_mobile df (flag_twin d)
  have turn := (generator_iff m).mp gj
  have geom := df.1.geometry
  have basic : Basis.Basic (FlagPlane (Links K) e f) (east r.spine) (north r.spine) j :=
    ⟨turn.panel,turn.panel.no_return (Polar.clean geom.spine geom.anchor),turn.turn⟩
  have lift := flag_lift r.spine
  have axis := lift.radial_iff (k:=east r.spine) (.inl rfl)
  have down {v : Flag (Links K) e f} (hv : ∃ U, Flow.At (FlagPlane (Links K) e f)
      (east r.spine) j U v) :
      ∃ U, Driven.Script (Links K) e U ∧ Intersects (Links K) e U v.point := by
    obtain ⟨V,pr,fast,lim⟩ := hv
    obtain ⟨U,sc,eq⟩ := Driven.script_down d gj pr fast
    exact ⟨U,sc,(eq v).mp (Repeat.samples_intersection m
      (Readings.printed_samples basic pr) fast lim)⟩
  intro x y rx ry edge
  obtain ⟨u,rfl⟩ := lift.onto x
  obtain ⟨v,rfl⟩ := lift.onto y
  rcases cover u v ((axis u).mpr rx) ((axis v).mpr ry) edge with left|right
  · obtain ⟨U,s,h⟩ := down left
    exact ⟨U,s,.inl h⟩
  obtain ⟨U,s,h⟩ := down right
  exact ⟨U,s,.inr h⟩

#print axioms hits_of_flag
#print axioms edges_of_flag
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
