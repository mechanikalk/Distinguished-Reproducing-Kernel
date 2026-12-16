import ReturnMidClassify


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

variable {L : X → X → X → Prop}

variable {R S T U V : X → X → Prop}


/-- The very same motion in both slots is exactly a central
    symmetry of the recovered table. -/
theorem mi_central (r : ReturnsAt K e f o) :
    sc_pair (Links K) D D ↔ CentralMotion K D := by
  constructor
  · intro m
    have l := mi_lift r m
    refine ⟨⟨m.1.1,m.1.2.1,fun a b z => (l.2.2 a b z).1⟩,?_⟩
    intro T h x u v a b xu xv ua vb
    exact sd_commute_rows r (sd_commute_linked r l T h xu xv ua vb)
  intro c
  obtain ⟨a,ea⟩ := c.1.1 e
  obtain ⟨⟨b,adj,unit⟩,sc⟩ := ordered_central_read r c ea
  have prod := (r.spine.incidence.projective_times r.spine.moves _ _ _).mpr unit
  have na := (live_factors r.spine prod r.spine.unit).1
  obtain ⟨N,m⟩ := script_sign_linked_scale r adj.radial na
  have line : LineMotion (Links K) D :=
    ⟨c.1.1,c.1.2.1,fun h => m.1.2.2 (sc _ _ h)⟩
  exact ⟨line,line,(Transport.links c.1).edge⟩

/-- A fresh intermediate row under a common motion. Only the
    incidence relation and the finite set of old samples occur. -/
def mi_grow (Q : X → X → Prop) (x : X) :=
  ∀ A : X → Prop, Batch A → (∃ y, A y) →
    (∀ y, A y → ∃ D, sc_pair Q D D ∧ D x y) →
    ∃ M z y, sc_pair Q M M ∧ M x z ∧ M z y ∧ A y ∧
      ∀ w, A w → ¬ SameRow Q z w

theorem mi_grow_iff (r : ReturnsAt K e f o) :
    mi_grow (Links K) x ↔ ordered_grows K x := by
  constructor
  · intro h A b i g
    obtain ⟨M,z,y,m,s⟩ := h A b i fun y a => by
      obtain ⟨D,d,t⟩ := g y a
      exact ⟨D,(mi_central r).mpr d,t⟩
    exact ⟨M,z,y,(mi_central r).mp m,s⟩
  intro h A b i g
  obtain ⟨M,z,y,m,s⟩ := h A b i fun y a => by
    obtain ⟨D,d,t⟩ := g y a
    exact ⟨D,(mi_central r).mp d,t⟩
  exact ⟨M,z,y,(mi_central r).mpr m,s⟩

theorem mi_joint (r : ReturnsAt K e f o) :
    ro_law (Links K) ↔ (∃ x, mi_grow (Links K) x) ∧ mi_two (Links K) := by
  have du := nx_partner r
  exact (mi_positive du).trans (and_congr (exists_congr fun _ => (mi_grow_iff r).symm)
    (mi_count du).symm)

#print axioms mi_central
#print axioms mi_grow
#print axioms mi_grow_iff
#print axioms mi_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
