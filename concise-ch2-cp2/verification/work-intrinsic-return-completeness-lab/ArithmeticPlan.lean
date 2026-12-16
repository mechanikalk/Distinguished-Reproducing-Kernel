import Scope

/-! A search over bounded numerical witnesses, independent of proof
    trees, derivability, and Gödel codes. The semantics uses a genuine
    finite universal quantifier for a bounded row. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option genInjectivity false
namespace Concise.ConstructiveScope.ArithmeticSearch
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness


inductive Plan : Type where
  | equal (a b : ATerm)
  | notEqual (a b : ATerm)
  | notLess (k : Nat) (a b : ATerm) (ha : k ∉ termRegisters a) (hb : k ∉ termRegisters b)
  | conj (p q : Plan)
  | disj (p q : Plan)
  | existsReg (i : Nat) (p : Plan)
  | bounded (i k : Nat) (b : ATerm) (ne : k ≠ i) (hi : i ∉ termRegisters b)
      (hk : k ∉ termRegisters b) (p : Plan)

def Plan.form : Plan → NFormula
  | .equal a b => .equal a b
  | .notEqual a b => .neg (.equal a b)
  | .notLess k a b _ _ => .neg (lessAt k a b)
  | .conj p q => .conj p.form q.form
  | .disj p q => .disj p.form q.form
  | .existsReg i p => .existsReg i p.form
  | .bounded i k b _ _ _ p => boundedAt i k b p.form

theorem Plan.supported (p : Plan) : Supported p.form := by
  induction p with
  | equal a b => exact .equal _ _
  | notEqual a b => exact .notEqual _ _
  | notLess k a b ha hb => exact .notLess _ _ _ ha hb
  | conj p q hp hq => exact .conj hp hq
  | disj p q hp hq => exact .disj hp hq
  | existsReg i p hp => exact .existsReg i hp
  | bounded i k b ne hi hk p hp => exact .bounded _ _ _ ne hi hk hp

theorem plan_exists {φ : NFormula} (h : Supported φ) : ∃ p : Plan, p.form = φ := by
  induction h with
  | equal a b => exact ⟨.equal a b,rfl⟩
  | notEqual a b => exact ⟨.notEqual a b,rfl⟩
  | notLess k a b ha hb => exact ⟨.notLess k a b ha hb,rfl⟩
  | conj _ _ hp hq =>
    rcases hp with ⟨p,rfl⟩
    rcases hq with ⟨q,rfl⟩
    exact ⟨.conj p q,rfl⟩
  | disj _ _ hp hq =>
    rcases hp with ⟨p,rfl⟩
    rcases hq with ⟨q,rfl⟩
    exact ⟨.disj p q,rfl⟩
  | existsReg i _ hp =>
    rcases hp with ⟨p,rfl⟩
    exact ⟨.existsReg i p,rfl⟩
  | bounded i k b ne hi hk _ hp =>
    rcases hp with ⟨p,rfl⟩
    exact ⟨.bounded i k b ne hi hk p,rfl⟩

/-- The witness predicate E restricts existential variables only. -/
def Plan.run (E : Nat → Prop) : Plan → (Nat → Nat) → Prop
  | .equal a b, ρ => evalNumber ρ a = evalNumber ρ b
  | .notEqual a b, ρ => evalNumber ρ a ≠ evalNumber ρ b
  | .notLess _ a b _ _, ρ => evalNumber ρ b ≤ evalNumber ρ a
  | .conj p q, ρ => p.run E ρ ∧ q.run E ρ
  | .disj p q, ρ => p.run E ρ ∨ q.run E ρ
  | .existsReg i p, ρ => ∃ n, E n ∧ p.run E (Function.update ρ i n)
  | .bounded i _ b _ _ _ p, ρ => ∀ n, n ≤ evalNumber ρ b → p.run E (Function.update ρ i n)

def Plan.sat (p : Plan) (ρ : Nat → Nat) : Prop := p.run (fun _ => True) ρ
def Plan.box (p : Plan) (ρ : Nat → Nat) (B : Nat) : Prop := p.run (fun n => n ≤ B) ρ

theorem Plan.mono (p : Plan) {E F : Nat → Prop} (imp : ∀ i, E i → F i)
    {ρ : Nat → Nat} : p.run E ρ → p.run F ρ := by
  induction p generalizing ρ with
  | equal | notEqual | notLess => exact fun h => h
  | conj p q hp hq => exact fun h => ⟨hp h.1,hq h.2⟩
  | disj p q hp hq => exact fun h => Or.elim h (fun g => .inl (hp g)) (fun g => .inr (hq g))
  | existsReg i p hp =>
    rintro ⟨n,hn,h⟩
    exact ⟨n,imp n hn,hp h⟩
  | bounded i k b ne hi hk p hp => exact fun h n hn => hp (h n hn)

theorem Plan.extend (p : Plan) {ρ : Nat → Nat} {a b : Nat} (h : a ≤ b) :
    p.box ρ a → p.box ρ b :=
  p.mono (fun _ m => Nat.le_trans m h)

theorem uniform (G : Nat → Nat → Prop)
    (keep : ∀ i a b, a ≤ b → G i a → G i b)
    (n : Nat) (h : ∀ i, i ≤ n → ∃ m, G i m) : ∃ m, ∀ i, i ≤ n → G i m := by
  induction n with
  | zero =>
    obtain ⟨m,yes⟩ := h 0 (Nat.le_refl _)
    refine ⟨m,fun i hi => ?_⟩
    have e := Nat.eq_zero_of_le_zero hi
    subst i
    exact yes
  | succ n ih =>
    obtain ⟨a,old⟩ := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    obtain ⟨b,last⟩ := h (n+1) (Nat.le_refl _)
    refine ⟨a+b,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact keep _ _ _ (Nat.le_add_left b a) last
    exact keep _ _ _ (Nat.le_add_right a b) (old i (Nat.le_of_lt_succ lt))

theorem Plan.bounded_iff (p : Plan) (ρ : Nat → Nat) : p.sat ρ ↔ ∃ B, p.box ρ B := by
  constructor
  · induction p generalizing ρ with
    | equal | notEqual | notLess => exact fun h => ⟨0,h⟩
    | conj p q hp hq =>
      intro h
      obtain ⟨a,ha⟩ := hp ρ h.1
      obtain ⟨b,hb⟩ := hq ρ h.2
      exact ⟨a+b,p.extend (Nat.le_add_right a b) ha,q.extend (Nat.le_add_left b a) hb⟩
    | disj p q hp hq =>
      rintro (h|h)
      · obtain ⟨a,ha⟩ := hp ρ h
        exact ⟨a,.inl ha⟩
      obtain ⟨b,hb⟩ := hq ρ h
      exact ⟨b,.inr hb⟩
    | existsReg i p hp =>
      rintro ⟨n,_,hn⟩
      obtain ⟨a,ha⟩ := hp _ hn
      exact ⟨n+a,n,Nat.le_add_right n a,p.extend (Nat.le_add_left a n) ha⟩
    | bounded i k b ne hi hk p hp =>
      intro h
      exact uniform (fun n m => p.box (Function.update ρ i n) m)
        (fun _ _ _ le => p.extend le) (evalNumber ρ b) (fun n hn => hp _ (h n hn))
  rintro ⟨B,h⟩
  exact p.mono (fun _ _ => True.intro) h

#print axioms Plan
#print axioms Plan.form
#print axioms Plan.supported
#print axioms plan_exists
#print axioms Plan.run
#print axioms Plan.sat
#print axioms Plan.box
#print axioms Plan.mono
#print axioms Plan.extend
#print axioms uniform
#print axioms Plan.bounded_iff
