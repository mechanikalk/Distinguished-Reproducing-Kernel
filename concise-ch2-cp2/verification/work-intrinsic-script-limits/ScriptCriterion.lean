import ScriptHits
import ScriptBack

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


theorem flag_iff (r : ReturnsAt K e f o) :
    let Q := FlagPlane (Links K) e f
    let a := east r.spine
    Repeat.Law K e f o ↔ ∃ j, Generator Q a j ∧ Flow.GraphClosed Q a j ∧
      ∀ x y, Radial Q a x → Radial Q a y → Q x y →
        (∃ U, Flow.At Q a j U x) ∨ (∃ U, Flow.At Q a j U y) := by
  intro Q a
  constructor
  · intro p
    obtain ⟨j,gj⟩ := flag_generator p
    exact ⟨j,gj,(flag_graph p gj).2,flag_coverage p gj⟩
  rintro ⟨j,gj,g,c⟩
  exact back_law r (hits_of_flag r gj g) (edges_of_flag r gj c)

theorem code_iff (r : ReturnsAt K e f o) :
    let Q := FlagPlane (Links K) e f
    let a := east r.spine
    let b := north r.spine
    Repeat.Law K e f o ↔ ∃ j, Generator Q a j ∧ Flow.Continuity Q a b j ∧
      ∀ x y, Radial Q a x → Radial Q a y → Q x y →
        (∃ C, Flow.Arrive Q a b j C x) ∨ (∃ C, Flow.Arrive Q a b j C y) := by
  intro Q a b
  refine (flag_iff r).trans ?_
  have basic {j} (gj : Generator Q a j) : Basis.Basic Q a b j := by
    have d := r.source.diagonal.tests
    have df := flag_tests d
    have turn := (generator_iff (twin_mobile df (flag_twin d))).mp gj
    have geom := df.1.geometry
    exact ⟨turn.panel,turn.panel.no_return (Polar.clean geom.spine geom.anchor),turn.turn⟩
  have at_iff {j} (gj : Generator Q a j) (x) :
      (∃ U, Flow.At Q a j U x) ↔ (∃ C, Flow.Arrive Q a b j C x) := by
    have h := basic gj
    constructor
    · rintro ⟨_,z⟩
      obtain ⟨c,_,lim⟩ := code_from_at h z
      exact ⟨c,lim⟩
    rintro ⟨_,z⟩
    obtain ⟨u,_,lim⟩ := code_from_arrive h z
    exact ⟨u,lim⟩
  constructor
  · rintro ⟨j,gj,g,c⟩
    exact ⟨j,gj,(code_graph_iff (basic gj)).mp g,fun x y rx ry inc =>
      (c x y rx ry inc).imp (at_iff gj x).mp (at_iff gj y).mp⟩
  rintro ⟨j,gj,g,c⟩
  exact ⟨j,gj,(code_graph_iff (basic gj)).mpr g,fun x y rx ry inc =>
    (c x y rx ry inc).imp (at_iff gj x).mpr (at_iff gj y).mpr⟩

#print axioms flag_iff
#print axioms code_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
