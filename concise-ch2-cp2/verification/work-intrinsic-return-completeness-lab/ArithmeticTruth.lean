import ArithmeticOpen
import ArithmeticPlan

/-! Relate positive satisfaction to the historical semantics. Negated
    counterexample and positive bounded row need not coincide by reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option genInjectivity false
namespace Concise.ConstructiveScope.ArithmeticSearch
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness


theorem term_absent (a : ATerm) (ρ : Nat → Nat) (k v : Nat) (h : k ∉ termRegisters a) :
    evalNumber (Function.update ρ k v) a = evalNumber ρ a := by
  apply term_agree
  intro j hj
  have ne : j ≠ k := fun e => h (e ▸ hj)
  exact Function.update_of_ne ne v ρ

theorem not_less_iff (ρ : Nat → Nat) (k : Nat) (a b : ATerm)
    (ha : k ∉ termRegisters a) (hb : k ∉ termRegisters b) :
    numberFormula ρ (.neg (lessAt k a b)) ↔ evalNumber ρ b ≤ evalNumber ρ a := by
  constructor
  · intro no
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨v,h⟩ := le_add_witness lt
    apply no
    refine ⟨v,?_⟩
    exact (congrArg (fun x => x + 1) (congrArg₂ Nat.add
      (term_absent a ρ k v ha) (Function.update_self k v ρ))).trans
      ((Nat.add_right_comm _ v 1).trans (h.symm.trans (term_absent b ρ k v hb).symm))
  rintro le ⟨v,h⟩
  have e : evalNumber ρ a + v + 1 = evalNumber ρ b :=
    (congrArg (fun x => x + 1) (congrArg₂ Nat.add
      (term_absent a ρ k v ha) (Function.update_self k v ρ))).symm.trans
      (h.trans (term_absent b ρ k v hb))
  exact Nat.not_lt_of_ge le (e ▸ Nat.lt_succ_of_le (Nat.le_add_right _ v))

theorem gate (ρ : Nat → Nat) (i k : Nat) (b : ATerm)
    (ne : k ≠ i) (hi : i ∉ termRegisters b) (hk : k ∉ termRegisters b) (j : Nat) :
    numberFormula (Function.update ρ i j) (.neg (lessAt k b (.ref i))) ↔
    j ≤ evalNumber ρ b := by
  have miss : k ∉ termRegisters (.ref i) := fun m =>
    List.not_mem_nil (((mem_cons_iff k i []).mp m).resolve_left ne)
  apply Iff.trans (not_less_iff _ _ _ _ hk miss)
  change Function.update ρ i j i ≤ evalNumber (Function.update ρ i j) b ↔ _
  rw [Function.update_self,term_absent b ρ i j hi]

theorem Plan.sound (p : Plan) (ρ : Nat → Nat) :
    p.sat ρ → numberFormula ρ p.form := by
  induction p generalizing ρ with
  | equal | notEqual => exact fun h => h
  | notLess k a b ha hb => exact (not_less_iff ρ k a b ha hb).mpr
  | conj p q hp hq => exact fun h => ⟨hp ρ h.1,hq ρ h.2⟩
  | disj p q hp hq => exact fun h => Or.elim h (fun g => .inl (hp ρ g)) (fun g => .inr (hq ρ g))
  | existsReg i p hp =>
    rintro ⟨n,_,h⟩
    exact ⟨n,hp _ h⟩
  | bounded i k b ne hi hk p hp =>
    rintro h ⟨n,m,no⟩
    exact no (hp _ (h n ((gate ρ i k b ne hi hk n).mp m)))

theorem Plan.weak (p : Plan) (ρ : Nat → Nat) :
    numberFormula ρ p.form → ¬¬ p.sat ρ := by
  induction p generalizing ρ with
  | equal | notEqual => exact fun h no => no h
  | notLess k a b ha hb => exact fun h no => no ((not_less_iff ρ k a b ha hb).mp h)
  | conj p q hp hq => exact fun h no => hp ρ h.1 (fun a => hq ρ h.2 (fun b => no ⟨a,b⟩))
  | disj p q hp hq =>
    rintro (h|h) no
    · exact hp ρ h (fun yes => no (.inl yes))
    exact hq ρ h (fun yes => no (.inr yes))
  | existsReg i p hp =>
    rintro ⟨n,h⟩ no
    exact hp _ h (fun yes => no ⟨n,.intro,yes⟩)
  | bounded i k b ne hi hk p hp =>
    intro h no
    apply scClean_finite (fun A => ¬¬ A) (fun x d => d x)
      (fun g f d => g (fun x => f x d)) (fun j => p.sat (Function.update ρ i j))
      (evalNumber ρ b + 1)
    · intro j hj deny
      exact h ⟨j,(gate ρ i k b ne hi hk j).mpr (Nat.le_of_lt_succ hj),
        fun yes => hp _ yes deny⟩
    exact fun all => no (fun j hj => all j (Nat.lt_succ_of_le hj))

theorem Plan.positive (s : Stable) (p : Plan) (ρ : Nat → Nat) :
    numberFormula ρ p.form → p.sat ρ := by
  induction p generalizing ρ with
  | equal | notEqual => exact fun h => h
  | notLess k a b ha hb => exact (not_less_iff ρ k a b ha hb).mp
  | conj p q hp hq => exact fun h => ⟨hp ρ h.1,hq ρ h.2⟩
  | disj p q hp hq => exact fun h => Or.elim h (fun g => .inl (hp ρ g)) (fun g => .inr (hq ρ g))
  | existsReg i p hp =>
    rintro ⟨n,h⟩
    exact ⟨n,.intro,hp _ h⟩
  | bounded i k b ne hi hk p hp =>
    intro h j hj
    apply hp
    apply s _ _ p.supported
    exact fun no => h ⟨j,(gate ρ i k b ne hi hk j).mpr hj,no⟩

#print axioms term_absent
#print axioms not_less_iff
#print axioms gate
#print axioms Plan.sound
#print axioms Plan.weak
#print axioms Plan.positive
