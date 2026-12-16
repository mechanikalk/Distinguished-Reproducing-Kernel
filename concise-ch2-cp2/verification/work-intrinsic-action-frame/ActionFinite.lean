import ActionSelection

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

namespace ActionFrame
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

/- Building from the first letter allows all indices above one to
   share a single subtree. Only three instances of totality are needed
   at each node. Reverse the word at the end to recover prefix steps. -/
theorem finite_branches (h : Active K e f o) (n : Nat) (x a b c : X) :
    ∃ V : List Nat → X, V []=x ∧ ∀ w, w.length < n →
      K (V w) a (V (0::w)) ∧ K (V w) b (V (1::w)) ∧
        ∀ k, K (V w) c (V (Nat.succ (Nat.succ k)::w)) := by
  have total := value ((ActionFrame.criterion K).mp h).1
  have build (m : Nat) (y : X) :
      ∃ V : List Nat → X, V []=y ∧ ∀ w, w.length < m →
        K (V w) a (V (w ++ [0])) ∧ K (V w) b (V (w ++ [1])) ∧
          ∀ k, K (V w) c (V (w ++ [Nat.succ (Nat.succ k)])) := by
    induction m generalizing y with
    | zero => exact ⟨fun _ => y,rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
    | succ m ih =>
      obtain ⟨p,_,hp,_⟩ := total y a
      obtain ⟨q,_,hq,_⟩ := total y b
      obtain ⟨r,_,hr,_⟩ := total y c
      obtain ⟨A,ea,sa⟩ := ih p
      obtain ⟨B,eb,sb⟩ := ih q
      obtain ⟨C,ec,sc⟩ := ih r
      let V : List Nat → X
        | [] => y
        | 0::w => A w
        | 1::w => B w
        | Nat.succ (Nat.succ _)::w => C w
      refine ⟨V,rfl,?_⟩
      intro w lt
      cases w with
      | nil =>
        exact ⟨Eq.mpr (congrArg (K y a) ea) hp, Eq.mpr (congrArg (K y b) eb) hq,
          fun _ => Eq.mpr (congrArg (K y c) ec) hr⟩
      | cons i w =>
        have l : w.length < m := Nat.lt_of_succ_lt_succ lt
        cases i with
        | zero => exact sa w l
        | succ j =>
          cases j with
          | zero => exact sb w l
          | succ _ => exact sc w l
  let rev : List Nat → List Nat := List.foldr (fun i w => w ++ [i]) []
  have snoc (w : List Nat) (i : Nat) : (w ++ [i]).length = w.length.succ := by
    induction w with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  have size (w : List Nat) : (rev w).length = w.length := by
    induction w with
    | nil => rfl
    | cons i w ih => exact (snoc (rev w) i).trans (congrArg Nat.succ ih)
  obtain ⟨V,root,step⟩ := build n x
  exact ⟨fun w => V (rev w),root,fun w lt => step (rev w) ((size w).symm ▸ lt)⟩

#print axioms finite_branches

end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

