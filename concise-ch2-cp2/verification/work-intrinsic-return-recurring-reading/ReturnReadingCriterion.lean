import ReturnReadingGrowth
import ReturnProdLabReturn
import ReturnOrbitCriteria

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

/-- The returned comparison in the product test may be followed
in either direction, independently on both passes. -/
def rdr_datum (Q : X → X → Prop) :=
  (∀ D H, sc_pair Q D D → sc_pair Q H H →
      let T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧
  ∃ e o M, rdr_base Q e o M ∧ rg_recur Q M

theorem rdr_products (h : oc_frame Q e o M) :
    (∀ D H, sc_pair Q D D → sc_pair Q H H →
      let T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
    (∀ D H, sc_pair Q D D → sc_pair Q H H →
    let J := fun x y => ∃ z, Chain D H z x ∧ Chain H D z y
    ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) :=
  (pl_return (oc_forward h)).trans (oc_products h).symm

theorem rdr_exact : rdr_datum Q ↔ oc_datum Q := by
  constructor
  · rintro ⟨test,e,o,M,h⟩
    have prev := rdr_marked.mp h
    exact ⟨(rdr_products prev).mp test,e,o,M,prev⟩
  rintro ⟨test,e,o,M,h⟩
  exact ⟨(rdr_products h).mpr test,e,o,M,rdr_marked.mpr h⟩

theorem rdr_equation {L : X → X → X → Prop} :
    rf_solution Q e K L ↔
      ((∀ D H, sc_pair Q D D → sc_pair Q H H →
      let T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧ ∃ o M, rdr_base Q e o M ∧ rg_recur Q M) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  apply oc_equation.trans
  apply and_congr _ Iff.rfl
  constructor
  · rintro ⟨test,o,M,h⟩
    exact ⟨(rdr_products h).mpr test,o,M,rdr_marked.mpr h⟩
  rintro ⟨test,o,M,h⟩
  exact ⟨(rdr_products (rdr_marked.mp h)).mp test,o,M,rdr_marked.mp h⟩

theorem rdr_solution : rdr_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K) :=
  rdr_exact.trans oc_solution

/-- The same characterization can be stated in terms of newly
acquired comparisons or a positive comparison lost and recovered. -/
theorem rdr_observe :
    rdr_datum Q ↔ (∀ D H, sc_pair Q D D → sc_pair Q H H →
      let T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧
      ∃ e o M, rdr_base Q e o M ∧ (er_fresh Q e M ∨
        ∃ y z w k, M y z ∧ M z w ∧ Q y k ∧ ¬ Q z k ∧ Q w k) := by
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨e,o,M,h,r⟩
    exact ⟨e,o,M,h,(rdr_growth h).mp r⟩
  rintro ⟨e,o,M,h,r⟩
  exact ⟨e,o,M,h,(rdr_growth h).mpr r⟩

#print axioms rdr_datum
#print axioms rdr_products
#print axioms rdr_exact
#print axioms rdr_equation
#print axioms rdr_solution
#print axioms rdr_observe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
