import ReturnPolarityRepeat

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


variable {L A B : X → X → X → Prop}

/-- Compare any new evaluation on the incidence of either output
    with the old one. The diagonal tests may be at unrelated points. -/
theorem po_next (t : po_observe Q e K L)
    (s : po_observe (Links K) a A B ∨ po_observe (Links L) a A B) (x y : X) :
    (∃ z, ReadS L x x z ∧ ReadS A y y z) ↔ Agree K A ∧ Agree L B := by
  rcases s with s|s
  · have p := po_agreement (po_repeat t).1 s x y
    exact p.2.trans p.1.symm
  have p := po_agreement (po_repeat t).2 s x y
  exact p.2.trans p.1.symm

/-- At each step both candidate outputs, the unit, point matching,
    row presentation and productive trial can change. Either side
    can supply the next incidence. One shared unit reading per step
    is equivalent to exact retention of every output at every step. -/
theorem po_history (A B : Nat → X → X → X → Prop) (x y : Nat → X)
    (first : ∃ e, po_observe Q e (A 0) (B 0))
    (step : ∀ n, ∃ a, po_observe (Links (A n)) a (A (n+1)) (B (n+1)) ∨
      po_observe (Links (B n)) a (A (n+1)) (B (n+1))) :
    (∀ n, ∃ z, ReadS (B n) (x n) (x n) z ∧ ReadS (A (n+1)) (y n) (y n) z) ↔
    (∀ n, Agree (A 0) (A n) ∧ Agree (B 0) (B n)) := by
  have trial (n : Nat) : ∃ R e, po_observe R e (A n) (B n) := by
    cases n with
    | zero => exact ⟨Q,first⟩
    | succ n =>
      obtain ⟨a,h|h⟩ := step n
      · exact ⟨_,a,h⟩
      exact ⟨_,a,h⟩
  have eq (n : Nat) :
      (∃ z, ReadS (B n) (x n) (x n) z ∧ ReadS (A (n+1)) (y n) (y n) z) ↔
      Agree (A n) (A (n+1)) ∧ Agree (B n) (B (n+1)) := by
    obtain ⟨_,_,t⟩ := trial n
    obtain ⟨_,s⟩ := step n
    exact po_next t s _ _
  constructor
  · intro share n
    induction n with
    | zero => exact ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
    | succ n ih =>
      obtain ⟨a,b⟩ := (eq n).mp (share n)
      exact ⟨fun x y z => (ih.1 x y z).trans (a x y z),
        fun x y z => (ih.2 x y z).trans (b x y z)⟩
  intro keep n
  exact (eq n).mpr ⟨fun i j k => ((keep n).1 i j k).symm.trans ((keep (n+1)).1 i j k),
    fun i j k => ((keep n).2 i j k).symm.trans ((keep (n+1)).2 i j k)⟩

#print axioms po_next
#print axioms po_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
