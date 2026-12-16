import ArithmeticPlan

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option genInjectivity false
namespace Concise.ConstructiveScope.ArithmeticSearch
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness

def finiteAll (P : Nat → Prop) (d : ∀ i, Decidable (P i))
    (n : Nat) : Decidable (∀ i, i ≤ n → P i) := by
  induction n with
  | zero =>
    cases d 0 with
    | isFalse no => exact .isFalse fun h => no (h 0 (Nat.le_refl 0))
    | isTrue yes =>
      exact .isTrue (fun i hi => (Nat.eq_zero_of_le_zero hi).symm ▸ yes)
  | succ n ih =>
    cases ih with
    | isFalse no => exact .isFalse fun h => no (fun i hi => h i (Nat.le_succ_of_le hi))
    | isTrue old =>
      cases d (n+1) with
      | isFalse no => exact .isFalse fun h => no (h _ (Nat.le_refl _))
      | isTrue yes =>
        apply Decidable.isTrue
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | lt
        · exact yes
        exact old i (Nat.le_of_lt_succ lt)

def finiteEx (P : Nat → Prop) (d : ∀ i, Decidable (P i))
    (n : Nat) : Decidable (∃ i, i ≤ n ∧ P i) := by
  induction n with
  | zero =>
    cases d 0 with
    | isTrue yes => exact .isTrue ⟨0,Nat.le_refl _,yes⟩
    | isFalse no =>
      apply Decidable.isFalse
      rintro ⟨i,hi,h⟩
      exact no ((Nat.eq_zero_of_le_zero hi) ▸ h)
  | succ n ih =>
    cases ih with
    | isTrue old =>
      apply Decidable.isTrue
      obtain ⟨i,hi,h⟩ := old
      exact ⟨i,Nat.le_succ_of_le hi,h⟩
    | isFalse no =>
      cases d (n+1) with
      | isTrue yes => exact .isTrue ⟨_,Nat.le_refl _,yes⟩
      | isFalse last =>
        apply Decidable.isFalse
        rintro ⟨i,hi,h⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | lt
        · exact last h
        exact no ⟨i,Nat.le_of_lt_succ lt,h⟩

def Plan.check : (p : Plan) → (ρ : Nat → Nat) → (B : Nat) → Decidable (p.box ρ B)
  | .equal a b, ρ, _ => Nat.decEq (evalNumber ρ a) (evalNumber ρ b)
  | .notEqual a b, ρ, _ => inferInstanceAs (Decidable (evalNumber ρ a ≠ evalNumber ρ b))
  | .notLess _ a b _ _, ρ, _ => Nat.decLe (evalNumber ρ b) (evalNumber ρ a)
  | .conj p q, ρ, B =>
    letI := p.check ρ B
    letI := q.check ρ B
    inferInstanceAs (Decidable (p.box ρ B ∧ q.box ρ B))
  | .disj p q, ρ, B =>
    letI := p.check ρ B
    letI := q.check ρ B
    inferInstanceAs (Decidable (p.box ρ B ∨ q.box ρ B))
  | .existsReg i p, ρ, B =>
    finiteEx (fun n => p.box (Function.update ρ i n) B) (fun n => p.check (Function.update ρ i n) B) B
  | .bounded i _ b _ _ _ p, ρ, B =>
    finiteAll (fun n => p.box (Function.update ρ i n) B) (fun n => p.check (Function.update ρ i n) B) (evalNumber ρ b)

/-- Finite arithmetic calculation at one cutoff. -/
def Plan.test (p : Plan) (ρ : Nat → Nat) (B : Nat) : Bool :=
  @decide (p.box ρ B) (p.check ρ B)

theorem Plan.test_iff (p : Plan) (ρ : Nat → Nat) (B : Nat) :
    p.test ρ B = true ↔ p.box ρ B := by
  letI := p.check ρ B
  exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

theorem Plan.test_mono (p : Plan) (ρ : Nat → Nat) (m n : Nat) (le : m ≤ n) :
    p.test ρ m = true → p.test ρ n = true :=
  fun h => (p.test_iff ρ n).mpr (p.extend le ((p.test_iff ρ m).mp h))

theorem Plan.search_iff (p : Plan) (ρ : Nat → Nat) :
    (∃ n, p.test ρ n = true) ↔ p.sat ρ :=
  (exists_congr (fun n => p.test_iff ρ n)).trans (p.bounded_iff ρ).symm

#print axioms finiteAll
#print axioms finiteEx
#print axioms Plan.check
#print axioms Plan.test
#print axioms Plan.test_iff
#print axioms Plan.test_mono
#print axioms Plan.search_iff
