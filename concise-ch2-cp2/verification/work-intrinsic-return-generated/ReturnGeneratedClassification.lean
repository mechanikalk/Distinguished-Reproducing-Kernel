import ReturnGeneratedComparison
import ReturnGeneratedFirst
import ReturnGeneratedWitness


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


open Concise.FieldModel
variable {G H : Type} [Base G] [Base H]
variable {P : G → X → Prop} {a₁ a₂ a₃ : G}
variable {C D' : Y → Y → Y → Prop}

/-- A genuine reference solution, with a criterion for comparing any
    other solution to it in any witness frame. -/
theorem ge_classification :
    ∃ (X : Type) (Q : X → X → Prop) (e f o : X) (K L : X → X → X → Prop),
      rf_solution Q e K L ∧ cx_frame K e Q e f o ∧ ge_exhaustive Q e f o ∧
      ¬ cb_target K e ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (E : Y) C D, rf_solution R E C D →
      ∀ (Z : Type) (P : Z → Z → Prop) (a b c : Z), cx_frame C E P a b c →
        (ge_exhaustive P a b c ↔
         ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
           ir_carry G K C ∧ ir_carry G L D) := by
  obtain ⟨X,Q,e,f,o,h,s,gapless,missing⟩ := ge_first
  have r := tn_direct h
  have u := cx_direct h s
  refine ⟨X,Q,e,f,o,_,_,r,u,gapless,fun hit => missing ((cb_frame r u).mp hit),?_⟩
  intro Y R E C D j Z P a b c v
  exact ge_criterion r j u v gapless (ge_pair_match h s v.1 v.2.1)

theorem ge_failure :
    ¬ (∀ (X : Type) (Q : X → X → Prop) (e f o : X),
      rf_law Q e o → Start Q e f o → ge_exhaustive Q e f o) := by
  intro all
  obtain ⟨X,K,L,e,f,o,A,j,x,_,_,xx,miss,_⟩ := ge_strict
  exact miss (all X (Links K) e f o j.2.1 j.2.2.1 x xx)

#print axioms ge_classification
#print axioms ge_failure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
