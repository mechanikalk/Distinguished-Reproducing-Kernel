import StateRead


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

/-- A probe succeeds on a comparison with the diagonal at v inside
    the first set of copies of y. Can the same success be produced by
    traversing one edge from a copy to v and back? -/
def st_test (K : X → X → X → Prop) (y v : X) :=
  ∀ M N, LinkedPair K M N →
    (∃ a s t, SameProbes (Links K) y y a y ∧ K a v s ∧ K v v t ∧ ProbeHit (Links K) M s t) →
    ∃ w u z, SameProbes (Links K) y y w y ∧ K w v u ∧ K v w z ∧ ProbeHit (Links K) M u z

/-- One incident pair of opposite outputs, with both input points on
    the first line. No scalar, operator or coordinate marks occur here. -/
def st_turn (K : X → X → X → Prop) (y v : X) :=
  ∃ w u z, SameProbes (Links K) y y w y ∧ K w v u ∧ K v w z ∧ Links K u z

theorem st_test_iff (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    st_test K y v ↔ cl_full K := by
  have nv := (st_every r ny sv fresh).1
  refine Iff.trans ?_ (cl_star_iff r nv)
  constructor
  · rintro test M N pair ⟨a,s,t,av,vv,old⟩
    obtain ⟨i,si,_,out⟩ := st_read r ny sv fresh a v
    obtain ⟨w,u,z,_,wv,vw,hit⟩ := test M N pair ⟨i,s,t,si,((out s).1).mp av,vv,old⟩
    exact ⟨w,u,z,wv,vw,hit⟩
  rintro star M N pair ⟨a,s,t,_,av,vv,old⟩
  obtain ⟨w,u,z,wv,vw,hit⟩ := star M N pair ⟨a,s,t,av,vv,old⟩
  obtain ⟨i,si,_,out⟩ := st_read r ny sv fresh w v
  exact ⟨i,u,z,si,((out u).1).mp wv,((out z).2).mp vw,hit⟩

theorem st_turn_iff (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    st_turn K y v ↔ cl_identity K v := by
  constructor
  · rintro ⟨w,u,z,_,wv,vw,hit⟩ _
    exact ⟨w,u,z,wv,vw,hit⟩
  intro id
  obtain ⟨w,u,z,wv,vw,hit⟩ := id (cl_request r (st_every r ny sv fresh).1)
  obtain ⟨i,si,_,out⟩ := st_read r ny sv fresh w v
  exact ⟨i,u,z,si,((out u).1).mp wv,((out z).2).mp vw,hit⟩

theorem st_products (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    st_turn K y v ↔ ∃ d, ordered_products r.spine d :=
  (st_turn_iff r ny sv fresh).trans (cl_products r (st_every r ny sv fresh).1)

theorem st_thermal (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    st_test K y v ↔ st_turn K y v ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response K e f x (n+n+1) (m+m) w := by
  have nv := (st_every r ny sv fresh).1
  exact (st_test_iff r ny sv fresh).trans (((cl_star_iff r nv).symm.trans
    (cl_thermal r nv)).trans (and_congr (st_turn_iff r ny sv fresh).symm Iff.rfl))

theorem st_local : cl_datum K ↔ WholeComparison K ∧
    ∃ y v, ¬ Origin (Links K) y ∧ SameProbes (Links K) y y v y ∧
      ¬ SameRow (Links K) v y ∧ st_test K y v := by
  constructor
  · intro d
    obtain ⟨e,_,_,r⟩ := comparison_one.mp d.1
    obtain ⟨v,sv,new⟩ := st_at r r.active e e (Release.single e)
    exact ⟨d.1,e,v,r.active,sv,new e rfl,(st_test_iff r r.active sv (new e rfl)).mpr
      (cl_exact.mp d).2⟩
  rintro ⟨whole,y,v,ny,sv,fresh,test⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
  exact cl_exact.mpr ⟨whole,(st_test_iff r ny sv fresh).mp test⟩

#print axioms st_test
#print axioms st_turn
#print axioms st_test_iff
#print axioms st_turn_iff
#print axioms st_products
#print axioms st_thermal
#print axioms st_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
