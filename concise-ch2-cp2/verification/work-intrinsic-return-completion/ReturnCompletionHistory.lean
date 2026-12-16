import ReturnCompletionGrowth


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

variable {S : Nat → X → Prop}

theorem lub_coverage (j : cu_history K L e f o S) :
    (∀ n, Batch (S n)) ∧ ∀ x, ∃ n, S n x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cover,grow⟩ := j
  refine ⟨fun n => (grow n).1,?_⟩
  intro x
  obtain ⟨m,p⟩ := cover _ (Release.single x)
  exact ⟨m,p m (Nat.le_refl m) x rfl⟩

/-- The obstruction is a bounded set of actual table readings.
    No consequence is drawn from expansion alone. -/
theorem lub_history (j : cu_history K L e f o S) :
    ¬ lub_table K e ∧
    ∃ U, U o ∧ (∀ z, U z → ∃ x, ReadQ K o x z ∧ ReadQ L o x z) ∧
      ¬ ∃ a, lub_upper (Links K) e f U a ∧
        ∀ b, lub_upper (Links K) e f U b → NormBelow (Links K) e f a b := by
  obtain ⟨fin,all⟩ := lub_coverage j
  have h := j.2.2.2.1
  constructor
  · intro c
    obtain ⟨x,no⟩ := lub_uncovered h c S fin
    obtain ⟨n,u⟩ := all x
    exact no n u
  obtain ⟨W,w,read,gap⟩ := lub_gap j.2.1 j.2.2.1 S fin all
  obtain ⟨k,_,l,_⟩ := gp_frame_native h
  refine ⟨W,w,?_,gap⟩
  intro z u
  obtain ⟨x,p⟩ := read z u
  exact ⟨x,(k _ _ _).mpr p,(l _ _ _).mpr p⟩

/-- Both established histories fail the test, including the one with
    a cube root of the doubled unit. -/
theorem lub_examples :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o : X) (E F O : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      cu_history K L e f o S ∧ cu_history C D E F O A ∧
      ¬ cb_target K e ∧ cb_target C E ∧ ¬ lub_table K e ∧ ¬ lub_table C E := by
  obtain ⟨X,K,L,e,f,o,S,h,miss⟩ := cu_without
  obtain ⟨Y,C,D,E,F,O,A,k,hit⟩ := cu_with
  exact ⟨X,Y,K,L,C,D,e,f,o,E,F,O,S,A,h,k,miss,hit,(lub_history h).1,(lub_history k).1⟩

theorem lub_not_forced :
    ¬ (∀ (X : Type) (Q : X → X → Prop) (e : X) K L,
      rf_solution Q e K L → lub_table K e) := by
  intro every
  obtain ⟨X,K,L,e,f,o,S,h,_⟩ := cu_without
  exact (lub_history h).1 (every X _ e K L h.2.2.2.1)

#print axioms lub_coverage
#print axioms lub_history
#print axioms lub_examples
#print axioms lub_not_forced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
