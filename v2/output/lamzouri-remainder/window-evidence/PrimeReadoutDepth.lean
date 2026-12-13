import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Complex.Basic

/-!
# Rational degree, size and depth of arithmetic formulas

Each variable occurrence contributes at most one to the numerator and
denominator degrees. Binary gates add the bounds for their two subtrees.
Thus a depth h formula has degree at most 2^h. The same polynomials work
at every input where all divisions are valid.
-/

namespace CompactDualSpectrum.Readout

inductive Expr (m : ℕ) where
  | const (c : ℂ)
  | input (i : Fin m)
  | add (a b : Expr m)
  | sub (a b : Expr m)
  | mul (a b : Expr m)
  | div (a b : Expr m)

namespace Expr

variable {m : ℕ}

/-- Maximum number of binary gates on a path from a leaf to the output. -/
def depth : Expr m → ℕ
  | .const _ | .input _ => 0
  | .add a b | .sub a b | .mul a b | .div a b => max a.depth b.depth + 1

/-- Count occurrences of input variables in the expression tree. Constants
contribute zero, and a repeated subtree contributes once per occurrence. -/
def leaves : Expr m → ℕ
  | .const _ => 0
  | .input _ => 1
  | .add a b | .sub a b | .mul a b | .div a b => a.leaves + b.leaves

noncomputable def eval : Expr m → (Fin m → ℂ) → ℂ
  | .const c, _ => c
  | .input i, x => x i
  | .add a b, x => a.eval x + b.eval x
  | .sub a b, x => a.eval x - b.eval x
  | .mul a b, x => a.eval x * b.eval x
  | .div a b, x => a.eval x / b.eval x

/-- Require nonzero divisors at all levels of the expression. -/
def Regular : Expr m → (Fin m → ℂ) → Prop
  | .const _, _ | .input _, _ => True
  | .add a b, x | .sub a b, x | .mul a b, x => a.Regular x ∧ b.Regular x
  | .div a b, x => a.Regular x ∧ b.Regular x ∧ b.eval x ≠ 0

theorem leaves_le_pow_depth (e : Expr m) : e.leaves ≤ 2^e.depth := by
  induction e with
  | const c | input i => simp [leaves, depth]
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb =>
    rw [leaves, depth, pow_succ, mul_two]
    exact Nat.add_le_add
      (ha.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      (hb.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

private theorem mul_degree {P Q : MvPolynomial (Fin m) ℂ} {a b : ℕ}
    (hp : P.totalDegree ≤ a) (hq : Q.totalDegree ≤ b) :
    (P * Q).totalDegree ≤ a + b :=
  (MvPolynomial.totalDegree_mul P Q).trans (Nat.add_le_add hp hq)

/-- Uniform rational representation with a degree bound by variable occurrences. -/
theorem fraction_size (e : Expr m) :
    ∃ P Q : MvPolynomial (Fin m) ℂ, P.totalDegree ≤ e.leaves ∧ Q.totalDegree ≤ e.leaves ∧
      ∀ x, e.Regular x → MvPolynomial.eval x Q ≠ 0 ∧
        e.eval x = MvPolynomial.eval x P / MvPolynomial.eval x Q := by
  induction e with
  | const c =>
    refine ⟨MvPolynomial.C c, 1, ?_, ?_, ?_⟩ <;> simp [leaves, eval]
  | input i =>
    refine ⟨MvPolynomial.X i, 1, ?_, ?_, ?_⟩ <;> simp [leaves, eval]
  | add a b ia ib =>
    obtain ⟨P, Q, hp, hq, ha⟩ := ia
    obtain ⟨R, S, hr, hs, hb⟩ := ib
    refine ⟨P*S + Q*R, Q*S, (MvPolynomial.totalDegree_add _ _).trans
      (max_le (mul_degree hp hs) (mul_degree hq hr)), mul_degree hq hs, ?_⟩
    intro x hx
    obtain ⟨hQ, he⟩ := ha x hx.1
    obtain ⟨hS, hf⟩ := hb x hx.2
    rw [eval, he, hf, map_add, map_mul, map_mul, map_mul]
    exact ⟨mul_ne_zero hQ hS, div_add_div _ _ hQ hS⟩
  | sub a b ia ib =>
    obtain ⟨P, Q, hp, hq, ha⟩ := ia
    obtain ⟨R, S, hr, hs, hb⟩ := ib
    refine ⟨P*S - Q*R, Q*S, (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (mul_degree hp hs) (mul_degree hq hr)), mul_degree hq hs, ?_⟩
    intro x hx
    obtain ⟨hQ, he⟩ := ha x hx.1
    obtain ⟨hS, hf⟩ := hb x hx.2
    rw [eval, he, hf, map_sub, map_mul, map_mul, map_mul]
    exact ⟨mul_ne_zero hQ hS, div_sub_div _ _ hQ hS⟩
  | mul a b ia ib =>
    obtain ⟨P, Q, hp, hq, ha⟩ := ia
    obtain ⟨R, S, hr, hs, hb⟩ := ib
    refine ⟨P*R, Q*S, mul_degree hp hr, mul_degree hq hs, ?_⟩
    intro x hx
    obtain ⟨hQ, he⟩ := ha x hx.1
    obtain ⟨hS, hf⟩ := hb x hx.2
    rw [eval, he, hf, map_mul, map_mul]
    exact ⟨mul_ne_zero hQ hS, div_mul_div_comm _ _ _ _⟩
  | div a b ia ib =>
    obtain ⟨P, Q, hp, hq, ha⟩ := ia
    obtain ⟨R, S, hr, hs, hb⟩ := ib
    refine ⟨P*S, Q*R, mul_degree hp hs, mul_degree hq hr, ?_⟩
    intro x hx
    obtain ⟨hQ, he⟩ := ha x hx.1
    obtain ⟨_, hf⟩ := hb x hx.2.1
    have hn := hx.2.2
    rw [hf] at hn
    have hR := (div_ne_zero_iff.mp hn).1
    rw [eval, he, hf, map_mul, map_mul]
    refine ⟨mul_ne_zero hQ hR, ?_⟩
    rw [div_eq_mul_inv (_ / _) (_ / _), inv_div, div_mul_div_comm]

theorem fraction (e : Expr m) :
    ∃ P Q : MvPolynomial (Fin m) ℂ, P.totalDegree ≤ 2^e.depth ∧ Q.totalDegree ≤ 2^e.depth ∧
      ∀ x, e.Regular x → MvPolynomial.eval x Q ≠ 0 ∧
        e.eval x = MvPolynomial.eval x P / MvPolynomial.eval x Q := by
  obtain ⟨P, Q, hp, hq, he⟩ := e.fraction_size
  exact ⟨P, Q, hp.trans e.leaves_le_pow_depth, hq.trans e.leaves_le_pow_depth, he⟩

theorem fraction_on (e : Expr m) (S : Set (Fin m → ℂ)) (h : ∀ x ∈ S, e.Regular x) :
    ∃ P Q : MvPolynomial (Fin m) ℂ, P.totalDegree ≤ 2^e.depth ∧ Q.totalDegree ≤ 2^e.depth ∧
      ∀ x ∈ S, MvPolynomial.eval x Q ≠ 0 ∧
        e.eval x = MvPolynomial.eval x P / MvPolynomial.eval x Q := by
  obtain ⟨P, Q, hp, hq, he⟩ := e.fraction
  exact ⟨P, Q, hp, hq, fun x hx => he x (h x hx)⟩

#print axioms leaves_le_pow_depth
#print axioms fraction_size
#print axioms fraction
#print axioms fraction_on

end Expr
end CompactDualSpectrum.Readout
