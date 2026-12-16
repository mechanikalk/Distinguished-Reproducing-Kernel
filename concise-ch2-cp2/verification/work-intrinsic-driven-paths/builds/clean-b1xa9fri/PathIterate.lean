import PathReuse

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

namespace Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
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

theorem transport (p : Feedback K e f o) (a : Agree K L) : Feedback L e f o := by
  have s := ActionFrame.again (active (feedback_iff.mp p)) a
  have h : Equivalent (Links L) (Links K) :=
    fun x y => (or_congr (a.edges x y) (a.edges y x)).symm
  apply feedback_iff.mpr
  refine ⟨s.1,s.2.1,s.2.2.1,?_⟩
  intro U sc
  obtain ⟨x,y,v⟩ := (feedback_iff.mp p).2.2.2 U (script_along h sc)
  have eq := (redo_along a e U).edges
  exact ⟨x,y,(or_congr (eq x y) (eq y x)).mp v⟩

theorem step (p : Feedback K e f o) (sc : Script (Links K) e U) :
    let S := Redo K e U
    Agree K S ∧ Feedback S e f o ∧ Script (Links S) e U ∧
      VerifiedBit S (Feedback S e f o) := by
  have eq := Driven.reproduce (complete (feedback_iff.mp p)) sc
  have s := transport p eq
  have same : Equivalent (Links K) (Links (Redo K e U)) :=
    fun x y => or_congr (eq.edges x y) (eq.edges y x)
  exact ⟨eq,s,script_along same sc,((active_frame.mp (active (feedback_iff.mp s))).1.verified _).mpr s⟩

theorem iterate (p : Feedback K e f o) (A : Nat → X → X → X → Prop)
    (start : Agree K (A 0))
    (run : ∀ n, ∃ U, Script (Links (A n)) e U ∧
      Agree (Redo (A n) e U) (A (Nat.succ n))) (n : Nat) :
    Agree K (A n) ∧ Feedback (A n) e f o ∧ Conditions (A n) e f o ∧
      VerifiedBit (A n) (Feedback (A n) e f o) ∧
      VerifiedBit (A n) (∀ L : X → X → X → Prop, Feedback L e f o →
        ∀ U, Script (Links L) e U → Feedback (Redo L e U) e f o) := by
  have eq : Agree K (A n) := by
    induction n with
    | zero => exact start
    | succ k ih =>
      obtain ⟨_,sc,s⟩ := run k
      have back := (Driven.step (transport p ih) sc).1
      exact fun x y z => (ih x y z).trans ((back x y z).trans (s x y z))
  have t := transport p eq
  have src := (active_frame.mp (active (feedback_iff.mp t))).1
  exact ⟨eq,t,complete (feedback_iff.mp t),(src.verified _).mpr t,
    (src.verified _).mpr (fun _ g _ sc => (Driven.step g sc).2.1)⟩

/- The same script actually runs indefinitely. The recurrence is on
   relations, without selecting a function for any of their cells. -/
theorem repeats (p : Feedback K e f o) (sc : Script (Links K) e U) :
    ∃ A : Nat → X → X → X → Prop, A 0 = K ∧ ∀ n,
      A n.succ = Redo (A n) e U ∧ Script (Links (A n)) e U ∧ Agree K (A n) ∧
        Feedback (A n) e f o := by
  let A : Nat → X → X → X → Prop := fun n => Nat.rec (motive:=fun _ => X → X → X → Prop) K (fun _ L => Redo L e U) n
  refine ⟨A,rfl,fun n => ⟨rfl,?_⟩⟩
  induction n with
  | zero => exact ⟨sc,fun _ _ _ => Iff.rfl,p⟩
  | succ n ih =>
    obtain ⟨eq,next,again,_⟩ := Driven.step ih.2.2 ih.1
    exact ⟨again,fun x y z => (ih.2.1 x y z).trans (eq x y z),next⟩

#print axioms transport
#print axioms step
#print axioms iterate
#print axioms repeats

end Driven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
