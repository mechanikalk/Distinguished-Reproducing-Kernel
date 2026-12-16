import Lean
import Mathlib.Data.Finset.Basic

/-! Exact support statements for the list quotient. -/
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 5000000
namespace Concise.QuotientBoundary
open Lean Elab Term Meta in
elab "supportType% " n:ident : term => do
  return (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo n)).type

universe u_1
def unionType : Prop := supportType% Multiset.ndunion._proof_1
def eraseType : Prop := supportType% Multiset.erase._proof_1
def memType : Prop := supportType% Multiset.Mem._proof_1
def nodupType : Prop := supportType% Multiset.Nodup._proof_1
def consType : Prop := supportType% Multiset.cons._proof_1

def sound : Prop :=
  ∀ {α : Type u_1} [DecidableEq α] (l r : List α), l.Perm r →
    Quot.mk (List.isSetoid α).r l = Quot.mk (List.isSetoid α).r r

variable {α : Type u_1}

theorem assoc (l m r : List α) : (l ++ m) ++ r = l ++ (m ++ r) := by
  induction l with
  | nil => rfl
  | cons a p h => exact congrArg (List.cons a) h

theorem adjacent {β : Sort _} (f : List α → β) :
    (∀ l r, List.Perm l r → f l = f r) ↔
    (∀ (p : List α) (x y : α) (t : List α),
       f (p ++ y :: x :: t) = f (p ++ x :: y :: t)) := by
  constructor
  · exact fun h p x y t => h _ _ ((List.Perm.refl p).append (List.Perm.swap x y t))
  · intro h l r q
    suffices ∀ p : List α, f (p ++ l) = f (p ++ r) from this []
    induction q with
    | nil => intro p; rfl
    | cons x _ ih =>
      intro p
      have e := ih (p ++ [x])
      rw [assoc, assoc] at e
      exact e
    | swap x y t => exact fun p => h p x y t
    | trans _ _ ih₁ ih₂ => exact fun p => (ih₁ p).trans (ih₂ p)

theorem consSwap : consType.{u_1} ↔
    ∀ {β : Type u_1} (a : β) (p : List β) (x y : β) (t : List β),
      Quot.mk (List.isSetoid β).r (a :: (p ++ y :: x :: t)) =
      Quot.mk (List.isSetoid β).r (a :: (p ++ x :: y :: t)) := by
  constructor
  · intro h β a
    exact (adjacent (fun l => Quot.mk (List.isSetoid β).r (a :: l))).mp (h a)
  · intro h β a
    exact (adjacent (fun l => Quot.mk (List.isSetoid β).r (a :: l))).mpr (h a)

theorem nodupSwap : nodupType.{u_1} ↔
    ∀ {β : Type u_1} (p : List β) (x y : β) (t : List β),
      (p ++ y :: x :: t).Nodup = (p ++ x :: y :: t).Nodup := by
  exact ⟨fun h {_} => (adjacent List.Nodup).mp h,
         fun h {_} => (adjacent List.Nodup).mpr h⟩

theorem memSwap : memType.{u_1} ↔
    ∀ {β : Type u_1} (a : β) (p : List β) (x y : β) (t : List β),
      (a ∈ p ++ y :: x :: t) = (a ∈ p ++ x :: y :: t) := by
  exact ⟨fun h {_} a => (adjacent (fun l => a ∈ l)).mp (h a),
         fun h {_} a => (adjacent (fun l => a ∈ l)).mpr (h a)⟩

theorem unionNecessary (h : unionType.{u_1}) : sound.{u_1} := by
  intro β dec l r perm
  exact h [] l [] r List.Perm.nil perm

theorem eraseHead [DecidableEq α] (a : α) (l : List α) : (a::l).erase a = l := by
  rw [List.erase]
  have e : (a == a) = true := by
    change decide (a = a) = true
    exact decide_eq_true rfl
  rw [e]

theorem eraseNecessary (h : eraseType.{u_1}) : sound.{u_1} := by
  intro β dec l r perm
  have both (a : β) := h a (a :: l) (a :: r) (perm.cons a)
  cases l with
  | cons a l =>
    have e := both a
    rw [eraseHead,eraseHead] at e
    exact e
  | nil =>
    cases r with
    | nil => rfl
    | cons a r =>
      have e := both a
      rw [eraseHead,eraseHead] at e
      exact e

theorem erasePerm [DecidableEq α] {l r : List α} (perm : l.Perm r) (a : α) :
    (l.erase a).Perm (r.erase a) := by
  induction perm with
  | nil => exact .nil
  | cons x h ih =>
    rw [List.erase, List.erase]
    cases x == a
    · exact .cons x ih
    · exact h
  | swap x y t =>
    rw [List.erase,List.erase,List.erase,List.erase]
    cases hx : x == a <;> cases hy : y == a
    · exact .swap _ _ _
    · exact .refl _
    · exact .refl _
    · have e : x = y := (of_decide_eq_true hx).trans (of_decide_eq_true hy).symm
      rw [e]
  | trans _ _ i j => exact i.trans j

theorem eraseIff : eraseType.{u_1} ↔ sound.{u_1} :=
  ⟨eraseNecessary, fun h {_} [_] a _ _ p => h _ _ (erasePerm p a)⟩

theorem lookupPerm [DecidableEq α] {l r : List α} (p : l.Perm r) (a : α) :
    l.contains a = r.contains a := by
  unfold List.contains
  induction p with
  | nil => rfl
  | cons x _ ih =>
    rw [List.elem, List.elem, ih]
  | swap x y t =>
    rw [List.elem, List.elem, List.elem, List.elem]
    cases a == x <;> cases a == y <;> rfl
  | trans _ _ ih jh => exact ih.trans jh

theorem insertPerm [DecidableEq α] {l r : List α} (p : l.Perm r) (a : α) :
    (l.insert a).Perm (r.insert a) := by
  unfold List.insert
  rw [lookupPerm p]
  by_cases h : r.contains a = true
  · rw [if_pos h,if_pos h]
    exact p
  · rw [if_neg h,if_neg h]
    exact p.cons a

theorem insertSwitch [DecidableEq α] (x y : α) (l : List α) :
    ((l.insert x).insert y).Perm ((l.insert y).insert x) := by
  by_cases h : x = y
  · rw [h]
  have xy : (x == y) = false := decide_eq_false h
  have yx : (y == x) = false := decide_eq_false (Ne.symm h)
  have helper (a b : α) (e : (a == b) = false) :
      (l.insert b).contains a = l.contains a := by
    unfold List.insert
    by_cases ha : l.contains b = true
    · rw [if_pos ha]
    rw [if_neg ha]
    unfold List.contains
    rw [List.elem,e]
  have e₁ := helper x y xy
  have e₂ := helper y x yx
  unfold List.insert at e₁ e₂ ⊢
  rw [e₁,e₂]
  by_cases a : l.contains x = true
  · rw [if_pos a,if_pos a]
  rw [if_neg a,if_neg a]
  by_cases b : l.contains y = true
  · rw [if_pos b,if_pos b]
  rw [if_neg b,if_neg b]
  exact .swap _ _ _

theorem unionPerm [DecidableEq α] {l r x y : List α} (p : l.Perm r) (q : x.Perm y) :
    (l.union x).Perm (r.union y) := by
  have left (t : List α) : (l.union t).Perm (r.union t) := by
    induction p with
    | nil => exact .refl _
    | cons a _ ih => exact insertPerm ih a
    | swap a b u => exact insertSwitch a b (u.union t)
    | trans _ _ i j => exact i.trans j
  refine (left x).trans ?_
  clear left p
  induction r with
  | nil => exact q
  | cons a _ ih => exact insertPerm ih a

theorem unionIff : unionType.{u_1} ↔ sound.{u_1} :=
  ⟨unionNecessary, fun h {_} [_] _ _ _ _ p q => h _ _ (unionPerm p q)⟩

/- Any proof of the indicated historical obligation supplies a particular
   equality on two permutations. The fresh kernel also tests whether mere
   reflexivity can establish each of these conclusions. -/

theorem witnessMem (h : memType.{0}) :
    (true ∈ [false,true]) = (true ∈ [true,false]) :=
  h true _ _ (.swap _ _ _)

theorem witnessNodup (h : nodupType.{0}) :
    [false,true].Nodup = [true,false].Nodup :=
  h _ _ (List.Perm.swap _ _ _)

theorem witnessCons (h : consType.{0}) :
    Quot.mk (List.isSetoid Bool).r [true,false,true] =
    Quot.mk (List.isSetoid Bool).r [true,true,false] :=
  h true _ _ (List.Perm.swap _ _ _)

theorem witnessUnion (h : unionType.{0}) :
    Quot.mk (List.isSetoid Bool).r [false,true] =
    Quot.mk (List.isSetoid Bool).r [true,false] :=
  unionNecessary h _ _ (.swap _ _ _)

theorem witnessErase (h : eraseType.{0}) :
    Quot.mk (List.isSetoid Bool).r [false,true] =
    Quot.mk (List.isSetoid Bool).r [true,false] :=
  eraseNecessary h _ _ (.swap _ _ _)

end Concise.QuotientBoundary
