import StateCoordinates


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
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
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- A single anchor never distinguishes the rows, even when all
    probes are read and the comparison is kept in both orders. -/
theorem st_one (r : ReturnsAt K e f o) (y : X) :
    ∃ x, SameProbes (Links K) y y x y ∧ ¬ SameRow (Links K) x y ∧
      ∀ z, (K y y z ↔ K x y z) ∧ (K y y z ↔ K y x z) := by
  obtain ⟨t,D,c,yt,al⟩ := r.rawOrient y
  rcases r.spine.split ((r.spine.aligned_axis _).mp al) with zero|live
  · have silent := (c.bridge.origin yt).mpr zero
    obtain ⟨x,nx,same,_⟩ := st_sweep r y
    exact ⟨x,same,fun row => nx (fun u h => silent u ((row u).mp h)),cl_copy r same⟩
  obtain ⟨x,same,new⟩ := st_at r (fun z => live ((c.bridge.origin yt).mp z)) y y (Release.single y)
  exact ⟨x,same,new y rfl,cl_copy r same⟩

/-- Two anchors suffice. Each pair of readings can be set independently.
    The two readings identify precisely the incidence row. -/
theorem st_rank (whole : WholeComparison K) :
    (∀ y, ∃ x, SameProbes (Links K) y y x y ∧ ¬ SameRow (Links K) x y) ∧
    ∃ y v, SameProbes (Links K) y y v y ∧ ¬ SameRow (Links K) v y ∧
      (∀ a b c d, ∃ x, SameProbes (Links K) a b x y ∧ SameProbes (Links K) c d x v) ∧
      ∀ x z, SameRow (Links K) x z ↔
        SameProbes (Links K) x y z y ∧ SameProbes (Links K) x v z v := by
  obtain ⟨e,_,_,r⟩ := comparison_one.mp whole
  obtain ⟨v,sv,fresh,_⟩ := st_one r e
  obtain ⟨co,pin⟩ := st_coordinates r r.active sv fresh
  refine ⟨?_,e,v,sv,fresh,co,?_⟩
  · intro y
    obtain ⟨x,s,n,_⟩ := st_one r y
    exact ⟨x,s,n⟩
  exact fun x z => ⟨fun row =>
    ⟨total_probe_rows links_swap row (fun _ => Iff.rfl),
      total_probe_rows links_swap row (fun _ => Iff.rfl)⟩,fun h => pin x z h.1 h.2⟩

theorem st_whole_row (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y)
    (hy : SameProbes (Links K) x y z y) (hv : SameProbes (Links K) x v z v) :
    ∀ L, FullReply K L → ∀ a b, (K x a b ↔ L z a b) ∧ (K a x b ↔ L a z b) := by
  have row := (st_coordinates r ny sv fresh).2 x z hy hv
  intro L reply a b
  have eq := MatchesAll.same (datum_full r.datum) reply
  exact ⟨(r.rows.2.2 row (fun _ => Iff.rfl) b).trans (eq _ _ _),
    (r.rows.2.2 (fun _ => Iff.rfl) row b).trans (eq _ _ _)⟩

/-- If a new point has to be an exact copy of one old point at
    *every* old anchor, no new row is possible once the two are present. -/
theorem st_frozen (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y)
    {S : X → Prop} (sy : S y) (mem : S v) :
    ¬ ∃ x z, S x ∧ (∀ a, S a → SameProbes (Links K) x a z a) ∧
       ∀ t, S t → ¬ SameRow (Links K) z t := by
  rintro ⟨x,z,sx,all,new⟩
  have pin := (st_coordinates r ny sv fresh).2 x z (all _ sy) (all _ mem)
  exact new x sx (fun i => (pin i).symm)

#print axioms st_one
#print axioms st_rank
#print axioms st_whole_row
#print axioms st_frozen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
