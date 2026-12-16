import ReturnRawObservation
import ReturnCubicLineSecond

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

/-- Each of the two internally constructed histories keeps its hypotheses
and satisfies the literal datum. Changing marks, renaming the labels or
interchanging the two faces cannot reconcile their answers. -/
theorem raw_histories :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o : X) (E I O : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      cu_history K L e f o S ∧ cu_history C D E I O A ∧
      ∀ P R, (P=Links K ∨ P=Links L) → (R=Links C ∨ R=Links D) →
        Concise.ContactInput.datum P ∧ Concise.ContactInput.datum R ∧
        (¬ raw_double P) ∧ raw_double R ∧
        ¬ ∃ G, Bridge P R G ∨ Bridge P (po_other R) G := by
  obtain ⟨X,K,L,e,f,o,S,h,miss⟩ := cu_without
  obtain ⟨Y,C,D,E,I,O,A,j,hit⟩ := cu_with
  refine ⟨X,Y,K,L,C,D,e,f,o,E,I,O,S,A,h,j,?_⟩
  intro P R p q
  have hp : rf_solution P e K L := by
    rcases p with rfl|rfl
    · exact h.2.2.2.1
    exact (rf_again h.2.2.2.1).2.1
  have jq : rf_solution R E C D := by
    rcases q with rfl|rfl
    · exact j.2.2.2.1
    exact (rf_again j.2.2.2.1).2.1
  exact ⟨sgl_literal.mpr (sgl_equation.mp hp).1.1,sgl_literal.mpr (sgl_equation.mp jq).1.1,
    fun w => miss ((raw_double_at hp).mp w),(raw_double_at jq).mpr hit,
    raw_conflict hp jq miss hit⟩

/-- Bare incidence statement. No scalar, unit, sign, motion, kernel,
field structure or isomorphism convention occurs in the separation. -/
theorem raw_distinct :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop),
      Concise.ContactInput.datum Q ∧ Concise.ContactInput.datum R ∧
      ¬ ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
        ∀ {x y u v}, G x u → G y v → (Q x y ↔ R u v) := by
  obtain ⟨X,Y,K,_,C,_,_,_,_,_,_,_,_,_,_,_,gap⟩ := raw_histories
  obtain ⟨h,j,_,_,no⟩ := gap (Links K) (Links C) (.inl rfl) (.inl rfl)
  refine ⟨X,Y,Links K,Links C,h,j,?_⟩
  rintro ⟨G,left,right,edge⟩
  exact no ⟨G,.inl ⟨left,right,edge⟩⟩

theorem raw_no_unique :
    ¬ (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop),
      Concise.ContactInput.datum Q → Concise.ContactInput.datum R → ∃ G, Bridge Q R G) := by
  intro all
  obtain ⟨X,Y,Q,R,h,j,no⟩ := raw_distinct
  obtain ⟨G,b⟩ := all _ _ _ _ h j
  exact no ⟨G,b.left,b.right,fun u v => b.edge u v⟩

#print axioms raw_histories
#print axioms raw_distinct
#print axioms raw_no_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
