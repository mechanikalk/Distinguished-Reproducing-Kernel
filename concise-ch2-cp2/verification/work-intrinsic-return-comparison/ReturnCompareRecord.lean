import ReturnCompareSelection
import ReturnCompareSplit
import ReturnCompareDiagonal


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


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Every finite batch list misses a point even inside the unit bound.
    The point has the same upper comparisons as an explicit history. -/
theorem rv_escape (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (c : rv_return K) (S : Nat → X → Prop)
    (fin : ∀ n, Batch (S n)) :
    ∃ x, Range.Precedes K x e ∧ (∀ n, ¬ S n x) ∧
      ∃ B, rv_growth K B ∧ ∀ y, Range.Precedes K x y ↔ rv_top K (rv_seen K B) y := by
  obtain ⟨B,g,b,miss⟩ := rv_diagonal h s r S fin
  obtain ⟨x,t⟩ := c B g ⟨e,b⟩
  refine ⟨x,(t e).mpr b,?_,B,g,t⟩
  intro n sx
  rcases miss n x sx with ⟨y,hy,bad⟩|⟨y,hy,bad⟩
  · exact bad ((t x).mp (Range.reflexive r x) y hy)
  exact bad ((t y).mpr hy)

/-- Simultaneous laws select the formulas in both examples. Neither
    table pair is carried to the other. Both have an explicit history
    defeating all possible replies while passing every finite test. -/
theorem rv_counter :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o : X) (E F O : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      hr_gap K L e f o S ∧ hr_gap C D E F O A ∧
      rv_gap K e ∧ rv_gap C E ∧ ¬ rv_return K ∧ ¬ rv_return C ∧
      ¬ cb_target K e ∧ cb_target C E ∧
      ∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D) := by
  obtain ⟨X,Y,K,L,C,D,e,f,o,E,F,O,S,A,h,j,miss,hit,sep⟩ := hr_counter
  have a := rv_history h.1
  have b := rv_history j.1
  exact ⟨X,Y,K,L,C,D,e,f,o,E,F,O,S,A,h,j,a,b,(rv_gap_reject h.1.1 a).1,
    (rv_gap_reject j.1.1 b).1,miss,hit,sep⟩

/-- The comparison criteria and their conditional costs can be recorded
    along with the selection theorem and the recording equivalences. -/
theorem rv_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (rv_return K ↔ dy_incidence Q) ∧
       (rv_closed K ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)) ∧
       (rv_return K → (Range.Unique K ↔ hr_lpo)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  obtain ⟨_,_,a,b⟩ := (rf_selection (rf_exist.mpr ⟨e,K,L,h⟩)).mp h
  exact (fold n _).1.mpr ((fold m _).2.mpr
    ⟨a,b,rv_main h,rv_split h,rv_radial_cost h,fold⟩)

#print axioms rv_escape
#print axioms rv_counter
#print axioms rv_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
