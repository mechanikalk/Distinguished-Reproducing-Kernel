import ArithmeticOpen
import ArithmeticPlan

/-! Substitution on positive searches. No functional extensionality is
    needed to commute assignments. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option genInjectivity false
namespace Concise.ConstructiveScope.ArithmeticSearch
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness


def Plan.sub (j n : Nat) : Plan → Plan
  | .equal a b => .equal (substituteA j (.lit n) a) (substituteA j (.lit n) b)
  | .notEqual a b => .notEqual (substituteA j (.lit n) a) (substituteA j (.lit n) b)
  | .notLess k a b ha hb =>
    .notLess k (substituteA j (.lit n) a) (substituteA j (.lit n) b)
      (scClean_keep ha j n) (scClean_keep hb j n)
  | .conj p q => .conj (p.sub j n) (q.sub j n)
  | .disj p q => .disj (p.sub j n) (q.sub j n)
  | .existsReg i p => .existsReg i (if i = j then p else p.sub j n)
  | .bounded i k b ne hi hk p =>
    .bounded i k (substituteA j (.lit n) b) ne (scClean_keep hi j n) (scClean_keep hk j n)
      (if i = j then p else p.sub j n)

theorem shift_less (j n k : Nat) (a b : ATerm)
    (ha : k ∉ termRegisters a) (hb : k ∉ termRegisters b) :
    substituteNFormula j n (lessAt k a b) =
      lessAt k (substituteA j (.lit n) a) (substituteA j (.lit n) b) := by
  by_cases h : k = j
  · subst j
    rw [substituteA_of_not_mem_clean k n a ha,substituteA_of_not_mem_clean k n b hb]
    unfold lessAt
    rw [scClean_bind,if_pos rfl]
  exact scClean_subLess h n a b

theorem Plan.sub_form (p : Plan) (j n : Nat) :
    (p.sub j n).form = substituteNFormula j n p.form := by
  induction p with
  | equal | notEqual => rfl
  | notLess k a b ha hb => exact congrArg NFormula.neg (shift_less j n k a b ha hb).symm
  | conj p q hp hq => exact congrArg₂ NFormula.conj hp hq
  | disj p q hp hq => exact congrArg₂ NFormula.disj hp hq
  | existsReg i p hp =>
    change NFormula.existsReg i (if i = j then p else p.sub j n).form =
      substituteNFormula j n (.existsReg i p.form)
    rw [scClean_bind]
    by_cases h : i = j
    · rw [if_pos h,if_pos h]
    rw [if_neg h,if_neg h,hp]
  | bounded i k b ne hi hk p hp =>
    change boundedAt i k (substituteA j (.lit n) b) (if i = j then p else p.sub j n).form =
      .neg (substituteNFormula j n (.existsReg i
        (.conj (.neg (lessAt k b (.ref i))) (.neg p.form))))
    rw [scClean_bind]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,if_pos rfl,substituteA_of_not_mem_clean i n b hi]
      rfl
    rw [if_neg h,if_neg h,hp]
    have miss : k ∉ termRegisters (.ref i) := fun m =>
      List.not_mem_nil (((mem_cons_iff k i []).mp m).resolve_left ne)
    change _ = NFormula.neg (.existsReg i (.conj
      (.neg (substituteNFormula j n (lessAt k b (.ref i))))
      (.neg (substituteNFormula j n p.form))))
    rw [shift_less j n k _ _ hk miss,scClean_ref,if_neg h]
    rfl


theorem update_congr (ρ σ : Nat → Nat) (h : ∀ u, ρ u = σ u)
    (i m u : Nat) : Function.update ρ i m u = Function.update σ i m u := by
  by_cases e : u = i
  · subst u
    rw [Function.update_self,Function.update_self]
  rw [Function.update_of_ne e,Function.update_of_ne e,h]

theorem Plan.agree (p : Plan) (ρ σ : Nat → Nat) (h : ∀ u, ρ u = σ u) :
    p.sat ρ → p.sat σ := by
  induction p generalizing ρ σ with
  | equal a b =>
    exact fun e => (eval_congr ρ σ h a).symm.trans (e.trans (eval_congr ρ σ h b))
  | notEqual a b =>
    exact fun no e => no ((eval_congr ρ σ h a).trans (e.trans (eval_congr ρ σ h b).symm))
  | notLess k a b ha hb =>
    change evalNumber ρ b ≤ evalNumber ρ a → evalNumber σ b ≤ evalNumber σ a
    rw [eval_congr ρ σ h a,eval_congr ρ σ h b]
    exact fun g => g
  | conj p q hp hq => exact fun g => ⟨hp _ _ h g.1,hq _ _ h g.2⟩
  | disj p q hp hq =>
    rintro (x|y)
    · exact .inl (hp _ _ h x)
    exact .inr (hq _ _ h y)
  | existsReg i p hp =>
    rintro ⟨m,t,g⟩
    exact ⟨m,t,hp _ _ (update_congr ρ σ h i m) g⟩
  | bounded i k b ne hi hk p hp =>
    intro g m hm
    apply hp _ _ (update_congr ρ σ h i m)
    exact g m ((eval_congr ρ σ h b).symm ▸ hm)

theorem Plan.instantiate (p : Plan) (ρ : Nat → Nat) (j n : Nat) :
    p.sat (Function.update ρ j n) → (p.sub j n).sat ρ := by
  have swap (σ : Nat → Nat) (i m : Nat) (e : i ≠ j) (u : Nat) :
      Function.update (Function.update σ j n) i m u =
        Function.update (Function.update σ i m) j n u := by
    by_cases a : u = i
    · subst u
      rw [Function.update_self,Function.update_of_ne e,Function.update_self]
    by_cases b : u = j
    · subst u
      rw [Function.update_of_ne e.symm,Function.update_self,Function.update_self]
    rw [Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne b,Function.update_of_ne a]
  have write (σ : Nat → Nat) (m u : Nat) :
      Function.update (Function.update σ j n) j m u = Function.update σ j m u := by
    by_cases e : u = j
    · subst u
      rw [Function.update_self,Function.update_self]
    rw [Function.update_of_ne e,Function.update_of_ne e,Function.update_of_ne e]
  induction p generalizing ρ with
  | equal a b =>
    exact fun h => (eval_substitution ρ j (.lit n) a).trans
      (h.trans (eval_substitution ρ j (.lit n) b).symm)
  | notEqual a b =>
    exact fun no eq => no ((eval_substitution ρ j (.lit n) a).symm.trans
      (eq.trans (eval_substitution ρ j (.lit n) b)))
  | notLess k a b ha hb =>
    change _ → evalNumber ρ (substituteA j (.lit n) b) ≤ evalNumber ρ (substituteA j (.lit n) a)
    rw [eval_substitution,eval_substitution]
    exact fun g => g
  | conj p q hp hq => exact fun g => ⟨hp ρ g.1,hq ρ g.2⟩
  | disj p q hp hq =>
    rintro (x|y)
    · exact .inl (hp ρ x)
    exact .inr (hq ρ y)
  | existsReg i p hp =>
    rintro ⟨m,t,g⟩
    refine ⟨m,t,?_⟩
    change (if i = j then p else p.sub j n).sat (Function.update ρ i m)
    by_cases e : i = j
    · subst i
      rw [if_pos rfl]
      exact p.agree _ _ (write ρ m) g
    rw [if_neg e]
    exact hp _ (p.agree _ _ (swap ρ i m e) g)
  | bounded i k b ne hi hk p hp =>
    intro g m hm
    have h : m ≤ evalNumber (Function.update ρ j n) b :=
      (eval_substitution ρ j (.lit n) b) ▸ hm
    change (if i = j then p else p.sub j n).sat (Function.update ρ i m)
    by_cases e : i = j
    · subst i
      rw [if_pos rfl]
      exact p.agree _ _ (write ρ m) (g m h)
    rw [if_neg e]
    exact hp _ (p.agree _ _ (swap ρ i m e) (g m h))

#print axioms Plan.sub
#print axioms shift_less
#print axioms Plan.sub_form
#print axioms update_congr
#print axioms Plan.agree
#print axioms Plan.instantiate
