import ReturnGeneratedClosure
import ReturnGeneratedSecond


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
open Concise.FieldModel.Ordered

variable {α β γ : series.Limit}

/-- No scalar generated from the marks can cube to the doubled unit. -/
theorem ge_outside (h : rf_law Q e o) (s : Start Q e f o)
    (u : Times Q e f x x y) (v : Times Q e f y x d) (w : Plus Q e f e e d) :
    ¬ cb_constructible Q e f o x := by
  intro c
  obtain ⟨α,i⟩ := (ge_iff h s x).mpr c
  obtain ⟨β,j⟩ := (ge_iff h s y).mpr (cb_mul c c u)
  obtain ⟨γ,l⟩ := (ge_iff h s d).mpr (cb_mul (cb_mul c c u) c v)
  have sq := (ge_read_times_iff h s i i j).mp u
  have cube := (ge_read_times_iff h s j i l).mp v
  have two := (ge_read_plus_iff h s (ge_read_one h s) (ge_read_one h s) l).mp w
  exact cb_series cb_rational α
    (((congrArg (fun a => series.mul a α) sq).trans cube).trans two.symm)

/-- A real witness to strict inclusion, in a history with all the tests. -/
theorem ge_strict :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (A : Nat → X → Prop),
      cu_history K L e f o A ∧ ∃ x y d,
        Adjoint (Links K) e f x x ∧ ¬ cb_constructible (Links K) e f o x ∧
        Times (Links K) e f x x y ∧ Times (Links K) e f y x d ∧
        Plus (Links K) e f e e d ∧ cu_read K A d := by
  obtain ⟨X,K,L,e,f,o,A,j,x,y,d,xx,u,v,w⟩ := ge_second
  exact ⟨_,_,_,_,_,_,_,j,x,y,d,xx,ge_outside j.2.1 j.2.2.1 u v w,u,v,w,
    (cu_image j d).mpr ⟨x,y,u,v⟩⟩

#print axioms ge_outside
#print axioms ge_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
