import ReturnHalfGap
import ReturnHalfSelection
import ReturnHalfFirst
import ReturnHalfSecond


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

/-- Two fully constructed, inequivalent solutions. Both satisfy
    radial uniqueness and the sharp thermal law at every scale.
    Both have failures of simultaneous reproduction. -/
theorem hr_counter :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o : X) (E F O : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      hr_gap K L e f o S ∧ hr_gap C D E F O A ∧
      ¬ cb_target K e ∧ cb_target C E ∧
      ∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D) := by
  obtain ⟨X,K,L,e,f,o,S,h,miss,bx,lx⟩ := hr_without
  obtain ⟨Y,C,D,E,F,O,A,j,hit,by',ly⟩ := hr_with
  exact ⟨X,Y,K,L,C,D,e,f,o,E,F,O,S,A,hr_failure h bx lx,hr_failure j by' ly,
    miss,hit,fun _ l r => cb_separate h.2.2.2.1 j.2.2.2.1 miss hit l r⟩

/-- The actual tables can record the formulas, the separation test,
    the thermal comparison, the global test and the recording rules. -/
theorem hr_record (h : rf_solution Q e K L) (r : ReturnsAt K e f o)
    (law : rf_law (Links K) e o) (s : Start (Links K) e f o) (n m : Nat) :
    fold_record K n (fold_record L m
      (Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (Range.Unique K ↔ hr_finite (Links K) e o) ∧
       (∀ a b : Nat, 1 ≤ b → (rg_decays K e f a b ↔ hr_finite (Links K) e o ∧ b < a)) ∧
       ((hr_return K L e o ∧ rg_decays K e f 3 2) ↔ (dy_incidence Q ∧ hr_lpo)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  obtain ⟨_,_,a,b⟩ := (rf_selection (rf_exist.mpr ⟨e,K,L,h⟩)).mp h
  exact (fold n _).1.mpr ((fold m _).2.mpr ⟨a,b,hr_radial law s r,
    fun _ _ pos => hr_cooling law s r pos,hr_joint_iff h r law s,fold⟩)

#print axioms hr_counter
#print axioms hr_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
