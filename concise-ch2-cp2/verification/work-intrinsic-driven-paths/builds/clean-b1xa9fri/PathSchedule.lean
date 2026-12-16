import ActionEntry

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

/- Row s visits (0,s), (1,s-1), ..., (s,0). A word is coded by
   one plus the position of the pair (tail code, first letter).
   Thus row s has space to print the word coded by s in reverse. -/
noncomputable def start (k : Nat) : Nat :=
  Nat.rec (motive:=fun _ => Nat) 0 (fun n v => v+n+1) k

def advance : Nat × Nat → Nat × Nat
  | (a,0) => (0,a+1)
  | (a,b+1) => (a+1,b)

noncomputable def cursor (k : Nat) : Nat × Nat :=
  Nat.rec (motive:=fun _ => Nat × Nat) (0,0) (fun _ p => advance p) k

theorem visit (j i : Nat) : cursor (start (j+i) + i) = (i,j) := by
  have row (n i j : Nat) (h : cursor n = (0,j+i)) : cursor (n+i) = (i,j) := by
    induction i generalizing j with
    | zero => exact h
    | succ i ih =>
      have t := h.trans (congrArg (fun a => (0,a)) (Nat.succ_add j i).symm)
      exact congrArg advance (ih (j+1) t)
  have first (n : Nat) : cursor (start n) = (0,n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have t := row (start n) n 0 (ih.trans (congrArg (fun a => (0,a)) (Nat.zero_add n).symm))
      exact congrArg advance t
  exact row _ i j (first (j+i))

noncomputable def stamp (w : List Nat) : Nat :=
  List.rec (motive:=fun _ => Nat) 0 (fun a _ v => start (a+v) + v + 1) w

noncomputable def digit (s k : Nat) : Nat :=
  Nat.rec (motive:=fun _ => Nat → Nat) (fun n => (cursor n.pred).2)
    (fun _ g n => g (cursor n.pred).1) k s

noncomputable def drive (n : Nat) : Nat :=
  digit ((cursor n).2 + (cursor n).1) (cursor n).2

noncomputable def history (d : Nat → Nat) (k : Nat) : List Nat :=
  Nat.rec (motive:=fun _ => List Nat) [] (fun n w => d n :: w) k

noncomputable def finish (w : List Nat) : Nat := start (stamp w) + stamp w + 1

theorem universal (w : List Nat) : ∃ v, history drive (finish w) = w ++ v := by
  let s := stamp w
  have scan (u : List Nat) (j i : Nat) (pos : j+i=s) (room : stamp u ≤ i)
      (read : ∀ k, digit s (j+k) = digit (stamp u) k) :
      ∃ v, history drive (start s + i + 1) = u ++ v := by
    induction u generalizing j i with
    | nil => exact ⟨_,rfl⟩
    | cons a u ih =>
      cases i with
      | zero => exact (Nat.not_succ_le_zero _ room).elim
      | succ i =>
        have hit : cursor (start s + i.succ) = (i.succ,j) :=
          pos ▸ visit j i.succ
        have decode : cursor (stamp (a::u)).pred = (stamp u,a) := visit a (stamp u)
        have head : drive (start s + i.succ) = a := by
          unfold drive
          rw [hit]
          exact (congrArg (fun n => digit n j) pos).trans
            ((read 0).trans (congrArg Prod.snd decode))
        have spare : stamp u ≤ i :=
          Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le_succ room)
        have tail (k : Nat) : digit s (j.succ+k) = digit (stamp u) k :=
          (congrArg (digit s) (Nat.succ_add j k)).trans ((read k.succ).trans
            (congrArg (fun p => digit p.1 k) decode))
        obtain ⟨v,eq⟩ := ih j.succ i ((Nat.succ_add j i).trans pos) spare tail
        exact ⟨v,congr (congrArg List.cons head) eq⟩
  exact scan w 0 s (Nat.zero_add s) (Nat.le_refl s)
    (fun k => congrArg (digit s) (Nat.zero_add k))

#print axioms visit
#print axioms universal

end Driven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
