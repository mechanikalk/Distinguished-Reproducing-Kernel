import ScriptFlag

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open MotionTest Fibres ContactsTest Readings Probes
open NativeIncidencePlane (Radial)

variable {X : Type} {K : X → X → X → Prop} {e f o : X}

/-- Reporting at the first endpoint exhibits a single script. Its
    intersection must be one of the two endpoints of this axial edge. -/
theorem reported_edge (r : ReturnsAt K e f o) (h : Repeat.Reports K e o) {x y : X}
    (rx : Radial (Links K) e x) (ry : Radial (Links K) e y) (edge : Links K x y) :
    ∃ U, Driven.Script (Links K) e U ∧
      (Intersects (Links K) e U x ∨ Intersects (Links K) e U y) := by
  obtain ⟨U,sc,⟨a,b,l,pr,ab⟩,test⟩ := Repeat.at_axis h ((r.spine.aligned_axis x).mpr rx)
  have ra := (r.spine.aligned_axis a).mp (Repeat.at_orbit sc l).aligned
  have hit := (RankTest.unit_at r ra (survives_unit r l).1).mp l
  refine ⟨U,sc,?_⟩
  rcases test a b l pr ab with eq|eq|eq
  · exact .inl (eq ▸ hit)
  · have same := print_neighbour r.spine ra ry (eq ▸ ab) (links_swap edge)
    exact .inr (same ▸ hit)
  exact (r.spine.origin y (eq ▸ edge)).elim

/-- Coverage on flags is independent of the chosen orientation.
    Only individual samples of the lifted script are used. -/
theorem flag_coverage (p : Repeat.Law K e f o) {j : Flag (Links K) e f}
    (gj : Generator (FlagPlane (Links K) e f) (east ((Repeat.criterion K).mp p).1.spine) j) :
    let g := ((Repeat.criterion K).mp p).1.spine
    let Q := FlagPlane (Links K) e f
    ∀ x y, Radial Q (east g) x → Radial Q (east g) y → Q x y →
      (∃ U, Flow.At Q (east g) j U x) ∨ (∃ U, Flow.At Q (east g) j U y) := by
  intro g Q x y rx ry edge
  obtain ⟨r,h,_⟩ := (Repeat.criterion K).mp p
  have d := r.source.diagonal.tests
  have l := flag_lift g
  have m := twin_mobile (flag_tests d) (flag_twin d)
  have axis := l.radial_iff (k:=east g) (.inl rfl)
  obtain ⟨U,sc,hit⟩ := reported_edge r h ((axis x).mp rx) ((axis y).mp ry) edge
  obtain ⟨⟨k,gk,pr⟩,fast,eq⟩ := Driven.script_lift d sc
  have graph := orient_printed ((generator_iff m).mp gk) ((generator_iff m).mp gj) pr
  have samples := Readings.printed_samples (flag_graph p gj).1 graph
  have lift (z : Flag (Links K) e f) (hz : Intersects (Links K) e U z.point) :
      ∃ V, Flow.At Q (east g) j V z :=
    ⟨_,graph,fast,Common.script_end m samples fast ((eq z).mpr hz)⟩
  exact hit.imp (lift x) (lift y)

#print axioms reported_edge
#print axioms flag_coverage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
