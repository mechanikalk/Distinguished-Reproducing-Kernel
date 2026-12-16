import PathSchedule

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
open ActionFrame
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

def input (a b c : X) : Nat → X
  | 0 => a
  | 1 => b
  | _ => c

/- The schedule is fixed independently of the table and of the
   subsequent questions about limits. No restart is available. -/
def Runs (K : X → X → X → Prop) (x a b c : X) :=
  ∃ V : Nat → X, V 0=x ∧ ∀ n, K (V n) (input a b c (drive n)) (V n.succ)

theorem read_digit {V : List Nat → X} {w : List Nat}
    (h : K (V w) a (V (0::w)) ∧ K (V w) b (V (1::w)) ∧
      ∀ k, K (V w) c (V (Nat.succ (Nat.succ k)::w))) (j : Nat) :
    K (V w) (input a b c j) (V (j::w)) := by
  cases j with
  | zero => exact h.1
  | succ k =>
    cases k with
    | zero => exact h.2.1
    | succ k => exact h.2.2 k

theorem from_tree (s : Branches K) (x a b c : X) : Runs K x a b c := by
  obtain ⟨V,v,tree⟩ := s x a b c
  exact ⟨fun n => V (history drive n),v,fun n => read_digit (tree _) (drive n)⟩

theorem finite_run (h : ActionFrame.Active K e f o) (x a b c : X) (m : Nat) :
    ∃ V : Nat → X, V 0=x ∧ ∀ n, n<m → K (V n) (input a b c (drive n)) (V n.succ) := by
  obtain ⟨V,v,tree⟩ := finite_branches h m x a b c
  have len (n : Nat) : (history drive n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  exact ⟨fun n => V (history drive n),v,fun n hn =>
    read_digit (tree (history drive n) (by rw [len]; exact hn)) (drive n)⟩

theorem run_iff (h : ActionFrame.Active K e f o) (x a b c : X) :
    Runs K x a b c ↔ ∃ S : Nat → Nat → X, ∀ m, S m 0=x ∧
      ∀ n, n<m → K (S m n) (input a b c (drive n)) (S m n.succ) := by
  constructor
  · rintro ⟨V,u,v⟩
    exact ⟨fun _ => V,fun _ => ⟨u,fun n _ => v n⟩⟩
  rintro ⟨S,t⟩
  have r := ((ActionFrame.criterion K).mp h).1
  have agree (n m : Nat) (lt : n ≤ m) : S m n = S m.succ n := by
    induction n with
    | zero => exact (t m).1.trans (t m.succ).1.symm
    | succ n ih =>
      have z := (t m).2 n lt
      rw [ih (Nat.le_of_lt lt)] at z
      exact single r z ((t m.succ).2 n (Nat.le_trans lt (Nat.le_succ _)))
  refine ⟨fun n => S n n,(t 0).1,?_⟩
  intro n
  change K (S n n) _ (S n.succ n.succ)
  rw [agree n n (Nat.le_refl _)]
  exact (t n.succ).2 n (Nat.le_refl _)

#print axioms input
#print axioms Runs
#print axioms read_digit
#print axioms from_tree
#print axioms finite_run
#print axioms run_iff

end Driven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
