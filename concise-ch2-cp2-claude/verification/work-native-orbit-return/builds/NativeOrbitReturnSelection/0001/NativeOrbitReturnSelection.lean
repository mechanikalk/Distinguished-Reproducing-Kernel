import NativeOrbitReturnGeometry
import NativeOrbitReturnDegree

/-! Canonical exact return on the recovered incidence, uniqueness with the unit fixed, and precise tests of agreement with the input table. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

theorem exact_graph (r : ReturnsAt K e f o) (a : Equivalent Q (Links K)) :
    Agree K (Dual Q e true) := by
  have u := (dual_tests_datum.mp r.datum).2
  exact fun x y z => (u x y z).trans (((datum_links r.datum).reverse.dual e true x y z).trans
    (a.reverse.dual e true x y z))

theorem orbit_same_graph (r : ReturnsAt K e f o) (w : ReturnsAt L e i k)
    (a : Equivalent (Links K) (Links L)) : Agree K L :=
  fun x y z => (exact_graph r (Q:=Links K) (fun _ _ => Iff.rfl) x y z).trans
    (exact_graph w a x y z).symm

theorem tests_return (d : DualTests Q e f o) :
    ReturnsAt (Dual Q e true) e f o ∧ Equivalent Q (Links (Dual Q e true)) := by
  have v := (tests_pair d).1
  exact ⟨datum_returns_at v,fun x y =>
    ((tests_reconstruct d).both.1 x y).trans (datum_links v x y).symm⟩

theorem orbit_sources :
    (∃ K, OrbitSource K e f o ∧ Equivalent Q (Links K)) ↔ DualTests Q e f o := by
  constructor
  · rintro ⟨_,s,a⟩
    exact move_tests s.diagonal.tests a.reverse
  intro d
  obtain ⟨v,a⟩ := tests_return d
  exact ⟨_,v.source,a⟩

theorem OrbitSource.canonical (s : OrbitSource K e f o) :
    let Q := Links K
    let T := Dual Q e true
    Partners T (Dual Q e false) e f o ∧ OrbitCriteria T e f o ∧ Equivalent Q (Links T) ∧
      (∀ L i k, ReturnsAt L e i k → Equivalent Q (Links L) → Agree T L) ∧
      (Agree K T ↔ ReturnsAt K e f o) := by
  have d := s.diagonal.tests
  obtain ⟨r,a⟩ := tests_return d
  have h := s.diagonal.1.edges
  exact ⟨tests_pair d,orbit_criteria_iff.mpr r,a,
    fun _ _ _ w b x y z => (exact_graph w b x y z).symm,
    fun c => datum_returns_at (dual_tests_datum.mpr
      ⟨move_tests d h,fun x y z => (c x y z).trans (h.dual e true x y z)⟩),
    fun w => exact_graph w (fun _ _ => Iff.rfl)⟩

theorem OrbitSource.candidates (s : OrbitSource K e f o) :
    Degrees (Links K) e (ChosenDegree (Links K) K e f o) ∧
      Agree K (PowerUnion (Links K) e f o (ChosenDegree (Links K) K e f o)) :=
  ⟨s.diagonal.degrees,s.diagonal.classify⟩

theorem orbit_selection :
    ReturnsAt K e f o ↔ OrbitSource K e f o ∧ HasReturn (Links K) K e f o ∧
      ∀ u v, K e e u → K e e v → u=v :=
  ⟨fun r => ⟨r.source,(diagonal_return_iff r.source.diagonal).mp r⟩,
   fun ⟨s,v⟩ => (diagonal_return_iff s.diagonal).mpr v⟩

theorem OrbitSource.single_cell (s : OrbitSource K e f o) :
    ∃ h j, Plus (Links K) e f e e h ∧ Plus (Links K) e f h e j ∧ h≠e ∧
      (Agree K (Dual (Links K) e true) ↔ (∃ z, K h e z ∧ Cube (Links K) e j z) ∧
        ∀ u v, K h e u → K h e v → u=v) := by
  obtain ⟨h,j,two,three,ne,iff⟩ := off_diagonal_return s.diagonal
  exact ⟨h,j,two,three,ne,s.canonical.2.2.2.2.trans iff⟩

#print axioms exact_graph
#print axioms orbit_same_graph
#print axioms tests_return
#print axioms orbit_sources
#print axioms OrbitSource.canonical
#print axioms OrbitSource.candidates
#print axioms orbit_selection
#print axioms OrbitSource.single_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
