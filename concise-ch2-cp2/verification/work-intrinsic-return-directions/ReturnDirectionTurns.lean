import ReturnDirectionEigen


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
variable {s n g : X}

/-- Require preservation only in the forward order, with labels fixed. -/
def dr_action (K : X → X → X → Prop) (M N : X → X → Prop) :=
  Covers M ∧ Covers N ∧ ∀ {x y u v z}, M x u → N y v → K x y z → K u v z

theorem dr_both (r : ReturnsAt K e f o) : dr_action K M N ↔ dr_pair K M N := by
  constructor
  · rintro ⟨m,n,h⟩
    refine ⟨m,n,?_⟩
    intro x y u v mx ny z
    obtain ⟨a,xy⟩ := Escape.table_value r x y
    obtain ⟨b,yx⟩ := Escape.table_value r y x
    obtain ⟨c,vu⟩ := Escape.table_value r v u
    have uv := h mx ny xy
    obtain rfl := adjoint_unique r.spine (Cycle.flip r xy yx) (Cycle.flip r uv vu)
    exact ⟨⟨h mx ny,fun w => (datum_functional r.datum _ _ _ _ uv w) ▸ xy⟩,
      ⟨fun w => (datum_functional r.datum _ _ _ _ yx w) ▸ vu,
       fun w => (datum_functional r.datum _ _ _ _ vu w) ▸ yx⟩⟩
  exact fun g => ⟨g.1,g.2.1,fun mx ny t => (g.2.2 mx ny _).1.mp t⟩

/-- Some live direction changes, but every direction is back by the
    second application. No exchange coordinates occur in this test. -/
def dr_turn (Q : X → X → Prop) (M : X → X → Prop) :=
  (∃ x y, ¬ Origin Q x ∧ M x y ∧ ¬ Aligned Q x y) ∧
    ∀ {x y z}, M x y → M y z → Aligned Q x z

def dr_test (K : X → X → X → Prop) :=
  ∀ M N, dr_action K M N → dr_turn (Links K) M → dr_invariant (Links K) M

theorem dr_exchange (r : ReturnsAt K e f o) (ra : Radial (Links K) e a) :
    dr_turn (Links K) (dr_swap (Links K) e f a) := by
  obtain ⟨ne,_,bad,ef,_⟩ := dr_swap_axes r ra
  refine ⟨⟨e,f,ne,ef,fun t => bad ((r.spine.aligned_axis f).mp t)⟩,?_⟩
  intro x y z xy yz
  obtain ⟨_,_,w,l,_,xw,wz⟩ := (dr_swap_twice r).mp ⟨y,xy,yz⟩
  exact ⟨w,l.ray xw,wz⟩

theorem dr_test_full (r : ReturnsAt K e f o) (test : dr_test K) : cl_full K := by
  apply (cl_iff r).mpr
  apply (script_sign_history_iff r).mpr
  apply script_sign_from_squares r
  intro a ra
  rcases r.spine.split ra with h|na
  · obtain rfl := r.spine.pin h
    exact ⟨_,r.spine.times_zero_right (zero_axis r.spine.origin)⟩
  obtain ⟨b,p⟩ := dr_swap_pair r ra na
  obtain ⟨_,_,nx,xy,dir⟩ := test _ _ ((dr_both r).mpr p) (dr_exchange r ra)
  exact dr_swap_aligned_root r nx xy dir

theorem dr_iff (r : ReturnsAt K e f o) : dr_spectral K ↔ cl_full K :=
  ⟨fun h => dr_test_full r (fun M N m _ => h M N ((dr_both r).mp m)),dr_eigen r⟩

theorem dr_restricted (r : ReturnsAt K e f o) : dr_test K ↔ dr_spectral K :=
  ⟨fun t => dr_eigen r (dr_test_full r t),fun s M N a _ => s M N ((dr_both r).mp a)⟩

#print axioms dr_action
#print axioms dr_both
#print axioms dr_turn
#print axioms dr_test
#print axioms dr_exchange
#print axioms dr_test_full
#print axioms dr_iff
#print axioms dr_restricted
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
