import ReturnSelection
import ReturnTransition

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

theorem stable_step (s : Restart F e f o) (a : Agree (Entries F) K)
    (tr : MotionTest.Trace (Links K) e U) :
    Agree (Entries F) (Redo K e U) := by
  have h := (recovers s).2 U ((trace_congr a e U).mpr tr)
  exact fun x y z => (h x y z).trans (redo_along a e U x y z)

/- Even the trace and its internal state type can change at each step.
   Each output is specified up to pointwise agreement. -/
theorem iterate (s : Restart F e f o) (A : Nat → X → X → X → Prop)
    (start : Agree (Entries F) (A 0))
    (step : ∀ n, ∃ U, MotionTest.Trace (Links (A n)) e U ∧
      Agree (Redo (A n) e U) (A (Nat.succ n))) (n : Nat) :
    Agree (Entries F) (A n) ∧ OrbitSource (A n) e f o ∧ IntrinsicChart (A n) e f o ∧
    PointLogic (A n) ∧ (∀ P, VerifiedBit (A n) P ↔ P) ∧ VerifiedBit (A n) (Restart F e f o) := by
  have h : Agree (Entries F) (A n) := by
    induction n with
    | zero => exact start
    | succ k ih =>
      obtain ⟨U,tr,eq⟩ := step k
      exact fun x y z => (stable_step s ih tr x y z).trans (eq x y z)
  have src := source_on_agreement ((ReflectionTest.local_iff F).mp s.1) h
  exact ⟨h,src,src.intrinsic_chart,src.point_logic,src.verified,(src.verified _).mpr s⟩

/- Produce an infinite trajectory by actual recursion, starting from
   any available trace. This does not require countable choice. -/
theorem trajectory (s : Restart F e f o) (tr : MotionTest.Trace (Links (Entries F)) e U) :
    ∃ A : Nat → X → X → X → Prop, A 0 = Entries F ∧
      ∀ n, A (Nat.succ n) = Redo (A n) e U ∧ MotionTest.Trace (Links (A n)) e U ∧
        Agree (Entries F) (A n) := by
  let A : Nat → X → X → X → Prop :=
    Nat.rec (motive:=fun _ => X → X → X → Prop) (Entries F) (fun _ B => Redo B e U)
  refine ⟨A,rfl,fun n => ⟨rfl,?_⟩⟩
  have h : Agree (Entries F) (A n) := by
    induction n with
    | zero => exact fun _ _ _ => Iff.rfl
    | succ _ ih => exact stable_step s ih ((trace_congr ih e U).mp tr)
  exact ⟨(trace_congr h e U).mp tr,h⟩

theorem can_iterate (s : Restart F e f o) :
    ∃ (U : X → X → Prop) (A : Nat → X → X → X → Prop), A 0 = Entries F ∧
      ∀ n, A (Nat.succ n) = Redo (A n) e U ∧ MotionTest.Trace (Links (A n)) e U ∧
        Agree (Entries F) (A n) := by
  obtain ⟨_,cp⟩ := (recovers s).1
  have r := (ReflectionTest.local_iff F).mp s.1
  obtain ⟨U,_,_,read,_⟩ := pair_exists r cp
  exact ⟨U,trajectory s ((readout_iff F r).mp read)⟩

#print axioms stable_step
#print axioms iterate
#print axioms trajectory
#print axioms can_iterate

end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
