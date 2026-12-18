import RHTraceDegree

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open TracePivot

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}
variable {w : rw_marked Q e o f M D P} {a b c d : Scalar w}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}

local infix:50 " ≐ " => TracePivot.eqv
local infixl:65 " +ᵣ " => TracePivot.add
local infixl:65 " -ᵣ " => TracePivot.sub
local infixl:70 " *ᵣ " => TracePivot.mul

/-- Every size has a list of exactly that length, with each label once. -/
theorem labels_size (n : Nat) :
    ∃ r : List (Fin n), r.Nodup ∧ (∀ j, List.Mem j r) ∧ r.length = n := by
  have build (k : Nat) (hk : k ≤ n) :
      ∃ r : List (Fin n), r.Nodup ∧ (∀ j, List.Mem j r ↔ j.val < k) ∧ r.length = k := by
    induction k with
    | zero =>
      refine ⟨[],List.Pairwise.nil,?_,rfl⟩
      intro j
      exact ⟨fun h => (by cases h), fun h => (Nat.not_lt_zero j.val h).elim⟩
    | succ k ih =>
      let a : Fin n := ⟨k,hk⟩
      obtain ⟨r,nd,mem,len⟩ := ih (Nat.le_of_succ_le hk)
      have fresh : ∀ j, List.Mem j r → a ≠ j := by
        intro j hj eq
        subst j
        exact Nat.lt_irrefl k ((mem a).mp hj)
      refine ⟨a :: r,List.Pairwise.cons fresh nd,?_,congrArg Nat.succ len⟩
      intro j
      constructor
      · intro h
        cases h with
        | head => exact Nat.lt_succ_self k
        | tail _ hj => exact Nat.lt_succ_of_lt ((mem j).mp hj)
      intro h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt|eq
      · exact .tail a ((mem j).mpr lt)
      have same : j = a := Fin.ext eq
      subst j
      exact .head _
  obtain ⟨r,nd,mem,len⟩ := build n (Nat.le_refl n)
  exact ⟨r,nd,fun j => (mem j).mpr j.isLt,len⟩

/-- A marked row consumes one slot without increasing the degree.
    In particular the marked series vanishes at the full row count. -/
theorem mark_vanish (all : enumeration Q o I H) (A B : ι → ι → Scalar w)
    (r : List ι) (m : Nat) (ge : r.length ≤ m) (l : List ι) :
    mark all A B r m l ≐ zero w := by
  revert l
  revert m
  induction r with
  | nil => exact fun _ _ _ => refl (zero w)
  | cons i t ih =>
    intro m ge l
    cases m with
    | zero => exact (Nat.not_lt_zero t.length ge).elim
    | succ n =>
      have tail : t.length ≤ n := Nat.le_of_succ_le_succ ge
      have head := contract_null (B i) (F:=det all A t (n+1))
        (det_vanish all A t (n+1) ge) l
      have keep := contract_null (delta w all i) (F:=mark all A B t (n+1))
        (ih (n+1) (Nat.le.step tail)) l
      have skip := contract_null (A i) (F:=mark all A B t n) (ih n tail) l
      exact chain (ac head (sub_eq (chain keep (rev skip)))) (az _)

#print axioms labels_size
#print axioms mark_vanish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
