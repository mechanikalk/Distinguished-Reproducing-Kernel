import ReturnOrbitEntry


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


/-- The two legs exchange the endpoints of an observed live pair. -/
def mi_swap (Q M N : X → X → Prop) :=
  ∃ x y, ¬ Origin Q x ∧ M x y ∧ N y x

/-- The same exchange occurs on a zero comparison of one table.
    The two motions are held fixed in this test. -/
def mi_contact (K : X → X → X → Prop) (o : X) (M N : X → X → Prop) :=
  ∃ x y, M x y ∧ N y x ∧ K x y o

def mi_test (K L : X → X → X → Prop) (o : X) :=
  ∀ M N, sc_pair (Links K) M N → mi_swap (Links K) M N →
    mi_contact K o M N ∨ mi_contact L o M N

theorem mi_lift (r : ReturnsAt K e f o) (m : sc_pair (Links K) M N) :
    LinkedPair K M N :=
  rl_lift (OrbitEquation.read r.2) (ob_all r)
    ((sc_pair_iff (dual_tests_start.mp (links_tests r.datum))).mp m)

/-- The first motion read at the unit and the inverse second
    motion read there give exactly adjoint values. -/
theorem mi_adjoint (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (ea : M e a) (be : N b e) : Adjoint (Links K) e f a b := by
  have p := r.spine
  have ra := (script_sign_linked_read r m ea).1
  have rb := (script_sign_linked_read r (linked_reverse m.swap) be).1
  have eb := (probe_pair p ((rl_old r m).2.2 ea be).1 a).mpr (p.unit_pair ra)
  exact pair_hermitian p eb (p.unit_pair rb)

theorem mi_fixed (r : ReturnsAt K e f o) (m : LinkedPair K M N) (ea : M e a) :
    mi_swap (Links K) M N ↔ Adjoint (Links K) e f a a := by
  constructor
  · rintro ⟨x,y,nx,xy,yx⟩
    obtain ⟨b,be⟩ := m.2.1.2.1 e
    have left := (script_sign_linked_read r m ea).2.2 _ _ xy
    have right := (script_sign_linked_read r (linked_reverse m.swap) be).2.2 x y yx
    have eq := ordered_scale_unique r.spine nx left right (fun _ => Iff.rfl)
    subst b
    exact mi_adjoint r m ea be
  intro fa
  obtain ⟨b,be⟩ := m.2.1.2.1 e
  have eq := adjoint_unique r.spine (mi_adjoint r m ea be) fa
  exact ⟨e,a,r.spine.unit,ea,eq ▸ be⟩

#print axioms mi_swap
#print axioms mi_contact
#print axioms mi_test
#print axioms mi_lift
#print axioms mi_adjoint
#print axioms mi_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
