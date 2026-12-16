import ReturnCubicLineStart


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

/-- A closed counterexample for the current return law. No instance of
    an external field and no assumption about selecting a family occur. -/
theorem cu_examples :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop) (e : X) (E : Y)
      (K L : X → X → X → Prop) (C D' : Y → Y → Y → Prop),
      rf_solution Q e K L ∧ rf_solution R E C D' ∧ ¬ cb_target K e ∧ cb_target C E ∧
      ∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D') :=
  cu_closure cu_floor cu_seed

/-- This is the negation of the right side of cx_universal. -/
theorem cu_no_single_orbit :
    ¬ (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e : X) (a : Y) K L C D, rf_solution Q e K L → rf_solution R a C D →
      ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
        ir_carry G K C ∧ ir_carry G L D) := by
  intro all
  obtain ⟨X,Y,Q,R,e,E,K,L,C,D,h,j,_,_,gap⟩ := cu_examples
  obtain ⟨G,left,right,k,_⟩ := all X Y Q R e E K L C D h j
  exact (gap G left right).1 k

theorem cu_no_single_fixed_line :
    ¬ (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e f o : X) (E F O : Y), rf_law Q e o → Start Q e f o →
      rf_law R E O → Start R E F O → ∃ T, cx_line Q e f R E F T) :=
  fun all => cu_no_single_orbit (cx_universal.mp all)

#print axioms cu_examples
#print axioms cu_no_single_orbit
#print axioms cu_no_single_fixed_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
