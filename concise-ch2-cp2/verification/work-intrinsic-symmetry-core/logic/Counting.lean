namespace Concise.Extraction
open LogicalStrength Tagged HelperLogic
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Screen
universe u v w
variable {X : Type} {K : X → X → X → Prop} {e f o : X}


/-- Repeated disjunction with zero and one copies given literally. -/
def copies (P : Prop) : Nat → Prop :=
  Nat.rec False (fun n r => Nat.rec P (fun _ _ => P ∨ r) n)

/-- A count expressed as a relation. It needs no decision procedure. -/
def count {α : Type u} (a : α) : List α → Nat → Prop :=
  List.rec (fun n => n=0) (fun b _ r n =>
    (a=b ∧ ∃ m, r m ∧ n=Nat.succ m) ∨ (a≠b ∧ r n))

def tally : Prop :=
  ∀ {α : Type u} (a : α) (l : List α) (n : Nat), count a l n → (a ∈ l) = copies (a=a) n

def addition : Prop :=
  ∀ {α : Type u} (a : α) (n m : Nat),
    (copies (a=a) n ∨ copies (a=a) m) = copies (a=a) (m+n)

theorem count_exists (d : splitEq.{u}) {α : Type u} (a : α) (l : List α) : ∃ n, count a l n := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons b l ih =>
    obtain ⟨n,h⟩ := ih
    rcases d a b with eq|ne
    · exact ⟨n.succ,Or.inl ⟨eq,n,h,rfl⟩⟩
    exact ⟨n,Or.inr ⟨ne,h⟩⟩

theorem cat {α : Type u} (a : α) (l r : List α) (n m : Nat) (h : count a l n)
    (g : count a r m) : count a (l ++ r) (m+n) := by
  induction l generalizing n with
  | nil =>
    have e : n=0 := h
    subst n
    exact g
  | cons b l ih =>
    change (a=b ∧ ∃ k, count a l k ∧ n=Nat.succ k) ∨ (a≠b ∧ count a l n) at h
    rcases h with ⟨eq,k,t,rfl⟩|⟨ne,t⟩
    · exact Or.inl ⟨eq,m+k,ih k t,rfl⟩
    exact Or.inr ⟨ne,ih n t⟩

def run {α : Type u} (a : α) : Nat → List α := Nat.rec [] (fun _ l => a::l)

theorem run_add {α : Type u} (a : α) (n m : Nat) : run a (m+n) = run a n ++ run a m := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons a) ih

theorem run_mem (app : raw18.{u}) (empty : raw21.{u}) (single : raw22.{u})
    {α : Type u} (a : α) (n : Nat) : (a ∈ run a n) = copies (a=a) n := by
  induction n with
  | zero => exact @empty α a
  | succ n ih =>
    cases n
    · exact @single α a a
    exact (@app α a [a] _).trans (congrArg₂ Or (@single α a a) ih)

theorem plus (app : raw18.{u}) (empty : raw21.{u}) (single : raw22.{u}) :
    addition.{u} := by
  intro α a n m
  have r := run_mem app empty single a
  exact (congrArg₂ Or (r n).symm (r m).symm).trans
    ((@app α a (run a n) (run a m)).symm.trans
      ((congrArg (fun l => a ∈ l) (run_add a n m).symm).trans (r _)))

theorem tally_mem (neg : negativeEquality.{u}) (app : raw18.{u})
    (empty : raw21.{u}) (single : raw22.{u}) : tally.{u} := by
  intro α a l n
  have add := @plus app empty single α a
  induction l generalizing n with
  | nil =>
    intro h
    have e : n=0 := h
    subst n
    exact @empty α a
  | cons b l ih =>
    intro h
    change (a=b ∧ ∃ k, count a l k ∧ n=Nat.succ k) ∨ (a≠b ∧ count a l n) at h
    apply Eq.trans (@cons_rule app single α b l a)
    rcases h with ⟨rfl,k,t,rfl⟩|⟨ne,t⟩
    · exact (congrArg₂ Or rfl (ih k t)).trans (add 1 k)
    exact (congrArg₂ Or (neg ne) (ih n t)).trans (add 0 n)

theorem count_exact (d : splitEq.{u}) (neg : negativeEquality.{u}) :
    raw18.{u} ∧ raw21.{u} ∧ raw22.{u} ↔ tally.{u} ∧ addition.{u} := by
  constructor
  · rintro ⟨app,empty,single⟩
    exact ⟨tally_mem neg app empty single,plus app empty single⟩
  rintro ⟨test,add⟩
  refine ⟨?_,fun {_} {a} => test a [] 0 rfl,?_⟩
  · intro α a l r
    obtain ⟨n,h⟩ := count_exists d a l
    obtain ⟨m,g⟩ := count_exists d a r
    exact (test a _ _ (cat a l r n m h g)).trans
      ((add a n m).symm.trans (congrArg₂ Or (test a l n h).symm (test a r m g).symm))
  intro α a b
  rcases d a b with h|h
  · subst b
    exact test a [a] 1 (Or.inl ⟨rfl,0,rfl,rfl⟩)
  exact (test a [b] 0 (Or.inr ⟨h,rfl⟩)).trans (neg h).symm

end Concise.Extraction
