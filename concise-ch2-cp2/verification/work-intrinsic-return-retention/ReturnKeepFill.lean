import ReturnKeepTrial
import ReturnKeepSeedRows
import ReturnKeepOrbit
import ReturnKeepRead
import ReturnKeepConverge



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


variable {L A B : X → X → X → Prop}


/-- The ordinary full reply of the sparse table evaluates the compact
    kernel, despite the lack of full probe preservation in the seed. -/
theorem kp_fill (st : Start Q e f o) :
    let S := kp_seed Q e o
    Agree (SaturatedRead S e f (JointRead S e f o)) (Dual Q e true) := by
  have p := (sx_table st).spine
  let S := kp_seed Q e o
  have eq : Equivalent Q (Links S) := kp_seed_links p
  have d := move_tests (dual_tests_start.mpr st) eq
  have edge : Equivalent (Links S) (KernelEdges S) :=
    fun x y => (eq x y).symm.trans (kp_seed_edge p x y)
  have move (D) (a : ProbeSymmetry (Links S) D) : Transport S D := by
    have g := probe_bridge a
    exact kp_seed_lift p ⟨g.left,g.right,fun h k =>
      (eq _ _).trans ((g.edge h k).trans (eq _ _).symm)⟩
  have roles {x y} (h : Role S x y) : SameRow (Links S) x y :=
    fun z => (eq x z).symm.trans ((kp_seed_roles p h z).trans (eq y z))
  have val := kp_read (kp_trial st) (dual_tests_start.mp d) roles
    (kp_orbit d.1.geometry.spine d.1.geometry.anchor edge move)
  exact fun x y z => (val x y z).trans (eq.dual e true x y z).symm

theorem kp_seed_old (st : Start Q e f o) :
    Subtable (kp_seed Q e o) (Dual Q e true) := by
  obtain ⟨r,v,_⟩ := sx_dual st
  rintro x y z (⟨h,rfl⟩ | ⟨rfl,rfl⟩)
  · exact (compact_link r).mpr ((v x y).mp h)
  exact r.1.1 y

theorem kp_seed_reply (st : Start Q e f o) :
    ∃ L, FullReply (kp_seed Q e o) L ∧ Agree L (Dual Q e true) := by
  have v := kp_fill st
  have w := kp_trial st
  obtain ⟨x,y,a,b,k⟩ := (v o e e).mpr ((sx_dual st).1.1.1 e)
  exact ⟨_,⟨e,f,o,w,⟨x,y,e,k⟩,rfl⟩,v⟩

theorem kp_link_eq (v : Agree K L) : Equivalent (Links K) (Links L) :=
  fun x y => or_congr (v.edges x y) (v.edges y x)

/-- The new comparisons include a formerly empty cell, so the first
    extension is strict. -/
theorem kp_proper (st : Start Q e f o) :
    ∃ L, kp_keep (kp_seed Q e o) L ∧ Agree L (Dual Q e true) ∧
      WholeComparison L ∧ (∃ z, L e e z) ∧ ¬ ∃ z, kp_seed Q e o e e z := by
  have p := (sx_table st).spine
  have eq := kp_seed_links p
  obtain ⟨r,v,_⟩ := sx_dual st
  obtain ⟨L,l,g⟩ := kp_seed_reply st
  have old : Subtable (kp_seed Q e o) L := fun x y z k => (g x y z).mpr (kp_seed_old st _ _ _ k)
  have w := (datum_full r.datum).congr (L:=L) (fun x y z => (g x y z).symm)
  have back := fun x y h => (eq x y).mp ((v x y).mpr ((kp_link_eq g x y).mp h))
  refine ⟨L,⟨l,old,back⟩,g,w,kp_complete ⟨l,old,back⟩ _ _,?_⟩
  rintro ⟨z,⟨hit,_⟩|⟨ee,_⟩⟩
  · exact Polar.clean p (dual_tests_start.mpr st).1.geometry.anchor e hit
  exact p.unit (ee.symm ▸ p.origin)

#print axioms kp_fill
#print axioms kp_seed_old
#print axioms kp_seed_reply
#print axioms kp_link_eq
#print axioms kp_proper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
