import ReturnOrbitContact
import ReturnSquareReturn
import ReturnProbeLine


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
/-- J relates the endpoints of the two product orders. One positive
comparison needs to recur after two applications of J. -/
def oc_datum (Q : X → X → Prop) :=
  (∀ D H, sc_pair Q D D → sc_pair Q H H →
    let J := fun x y => ∃ z, Chain D H z x ∧ Chain H D z y
    ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧
  ∃ e o M, oc_frame Q e o M

/-- The recurrence recovers the previous product condition on Q. -/
theorem oc_products (h : oc_frame Q e o M) :
    (∀ D H, sc_pair Q D D → sc_pair Q H H →
    let J := fun x y => ∃ z, Chain D H z x ∧ Chain H D z y
    ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
    (∀ D H, sc_pair Q D D → sc_pair Q H H → co_overlap Q D H) :=
  sq_return (oc_forward h)

theorem oc_exact : oc_datum Q ↔ cf_datum Q := by
  constructor
  · rintro ⟨test,e,o,M,h⟩
    exact ⟨(oc_products h).mp test,e,o,M,oc_forward h⟩
  rintro ⟨test,e,o,M,h⟩
  exact ⟨(sq_return h).mpr test,e,o,M,oc_backward h⟩

theorem oc_equation {L : X → X → X → Prop} :
    rf_solution Q e K L ↔
      ((∀ D H, sc_pair Q D D → sc_pair Q H H →
    let J := fun x y => ∃ z, Chain D H z x ∧ Chain H D z y
    ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧ ∃ o M, oc_frame Q e o M) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  apply cf_equation.trans
  apply and_congr _ Iff.rfl
  constructor
  · rintro ⟨test,o,M,h⟩
    exact ⟨(sq_return h).mpr test,o,M,oc_backward h⟩
  rintro ⟨test,o,M,h⟩
  exact ⟨(oc_products h).mp test,o,M,oc_forward h⟩

theorem oc_solution : oc_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K) :=
  oc_exact.trans cf_solution

#print axioms oc_datum
#print axioms oc_products
#print axioms oc_exact
#print axioms oc_equation
#print axioms oc_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
