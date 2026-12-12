import Init
import Concise.CompactCubicCore

/-!
# A sound interpretation of the finite cubic certificate

`Interpretation` is an explicit algebraic interface: its equations are
hypotheses for interpreting polynomials, not discharged geometric assumptions.
The natural-number interpretation below constructs every field of this
interface. A complex-number interpretation can be supplied separately.

Evaluation respects the actual distributive multiplication and the inductive
permutation certificate in `CompactCubicCore`. Consequently its ten-row table
evaluates to the cube of `1+x+y` in every supplied interpretation.
This file uses only Lean's core, with no classical choice or extra axioms.
-/

namespace Concise.PolynomialSemanticsCore

open CompactCubicCore

-- Lean's optional constructor `injEq` lemma uses propositional
-- extensionality. It is unused here; suppress its generation locally so
-- the complete compiled module, including generated theorems, is axiom-free.
set_option genInjectivity false in
/-- Laws required by the polynomial interpretation, explicitly supplied by
each interpretation. This is an algebraic interface, not a geometric axiom. -/
structure Interpretation (α : Type u) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

variable {α : Type u} (I : Interpretation α)

theorem zero_add (a : α) : I.add I.zero a = a :=
  (I.add_comm _ _).trans (I.add_zero _)

theorem one_mul (a : α) : I.mul I.one a = a :=
  (I.mul_comm _ _).trans (I.mul_one _)

theorem zero_mul (a : α) : I.mul I.zero a = I.zero :=
  (I.mul_comm _ _).trans (I.mul_zero _)

theorem add_mul (a b c : α) :
    I.mul (I.add a b) c = I.add (I.mul a c) (I.mul b c) := by
  rw [I.mul_comm (I.add a b) c, I.mul_add, I.mul_comm c a, I.mul_comm c b]

theorem add_left_comm (a b c : α) :
    I.add a (I.add b c) = I.add b (I.add a c) := by
  rw [← I.add_assoc, I.add_comm a b, I.add_assoc]

theorem mul_shuffle (a b c d : α) :
    I.mul (I.mul a b) (I.mul c d) = I.mul (I.mul a c) (I.mul b d) := by
  calc
    I.mul (I.mul a b) (I.mul c d) = I.mul a (I.mul b (I.mul c d)) :=
      I.mul_assoc _ _ _
    _ = I.mul a (I.mul (I.mul b c) d) :=
      congrArg (I.mul a) (I.mul_assoc _ _ _).symm
    _ = I.mul a (I.mul (I.mul c b) d) :=
      congrArg (fun z => I.mul a (I.mul z d)) (I.mul_comm _ _)
    _ = I.mul a (I.mul c (I.mul b d)) :=
      congrArg (I.mul a) (I.mul_assoc _ _ _)
    _ = I.mul (I.mul a c) (I.mul b d) := (I.mul_assoc _ _ _).symm

/-- Natural powers, defined from the interpretation's one and multiplication. -/
def power (x : α) : Nat → α
  | 0 => I.one
  | n + 1 => I.mul (power x n) x

theorem power_add (x : α) (m n : Nat) :
    power I x (m + n) = I.mul (power I x m) (power I x n) := by
  induction n with
  | zero => exact (I.mul_one _).symm
  | succ n ih =>
    change I.mul (power I x (m + n)) x =
      I.mul (power I x m) (I.mul (power I x n) x)
    rw [ih, I.mul_assoc]

theorem power_one (x : α) : power I x 1 = x := one_mul I x

/-- A monomial evaluated at two elements of the interpretation. -/
def monomial (x y : α) (e : Exponent) : α :=
  I.mul (power I x e.1) (power I y e.2)

theorem monomial_add (x y : α) (a b : Exponent) :
    monomial I x y (a.1 + b.1, a.2 + b.2) =
      I.mul (monomial I x y a) (monomial I x y b) := by
  unfold monomial
  rw [power_add, power_add]
  exact mul_shuffle I _ _ _ _

/-- Evaluate the multiplicity representation by adding every occurrence. -/
def evaluate (x y : α) : Polynomial → α
  | [] => I.zero
  | e :: p => I.add (monomial I x y e) (evaluate x y p)

theorem evaluate_append (x y : α) (p q : Polynomial) :
    evaluate I x y (p ++ q) = I.add (evaluate I x y p) (evaluate I x y q) := by
  induction p with
  | nil => exact (zero_add I _).symm
  | cons e p ih =>
    change I.add (monomial I x y e) (evaluate I x y (p ++ q)) =
      I.add (I.add (monomial I x y e) (evaluate I x y p)) (evaluate I x y q)
    rw [ih, I.add_assoc]

/-- Evaluation is invariant under an inductively witnessed permutation. -/
theorem evaluate_perm (x y : α) {p q : Polynomial} (h : p.Perm q) :
    evaluate I x y p = evaluate I x y q := by
  induction h with
  | nil => rfl
  | cons e h ih => exact congrArg (I.add (monomial I x y e)) ih
  | swap a b p => exact add_left_comm I _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem evaluate_shift (x y : α) (a : Exponent) (q : Polynomial) :
    evaluate I x y (q.map fun b => (a.1 + b.1, a.2 + b.2)) =
      I.mul (monomial I x y a) (evaluate I x y q) := by
  induction q with
  | nil => exact (I.mul_zero _).symm
  | cons b q ih =>
    change I.add (monomial I x y (a.1 + b.1, a.2 + b.2))
      (evaluate I x y (q.map fun b => (a.1 + b.1, a.2 + b.2))) =
      I.mul (monomial I x y a) (I.add (monomial I x y b) (evaluate I x y q))
    rw [monomial_add, ih, I.mul_add]

/-- Soundness of the core's distributive list multiplication. -/
theorem evaluate_multiply (x y : α) (p q : Polynomial) :
    evaluate I x y (multiply p q) = I.mul (evaluate I x y p) (evaluate I x y q) := by
  induction p with
  | nil => exact (zero_mul I _).symm
  | cons a p ih =>
    change evaluate I x y
      ((q.map fun b => (a.1 + b.1, a.2 + b.2)) ++ multiply p q) =
      I.mul (I.add (monomial I x y a) (evaluate I x y p)) (evaluate I x y q)
    rw [evaluate_append, evaluate_shift, ih, add_mul]

/-- Multiplicity means repeated addition, with no external numeral cast. -/
def repeatAdd (n : Nat) (a : α) : α :=
  match n with
  | 0 => I.zero
  | n + 1 => I.add a (repeatAdd n a)

/-- Interpret each table row by its coefficient and monomial. -/
def evaluateTable (x y : α) : List (Exponent × Nat) → α
  | [] => I.zero
  | (e, n) :: t => I.add (repeatAdd I n (monomial I x y e)) (evaluateTable x y t)

theorem evaluate_replicate (x y : α) (e : Exponent) (n : Nat) :
    evaluate I x y (List.replicate n e) = repeatAdd I n (monomial I x y e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change I.add (monomial I x y e) (evaluate I x y (List.replicate n e)) =
      I.add (monomial I x y e) (repeatAdd I n (monomial I x y e))
    exact congrArg (I.add (monomial I x y e)) ih

theorem evaluate_inflate (x y : α) (t : List (Exponent × Nat)) :
    evaluate I x y (inflate t) = evaluateTable I x y t := by
  induction t with
  | nil => rfl
  | cons term t ih =>
    change evaluate I x y (List.replicate term.2 term.1 ++ inflate t) =
      I.add (repeatAdd I term.2 (monomial I x y term.1)) (evaluateTable I x y t)
    rw [evaluate_append, evaluate_replicate, ih]

theorem evaluate_linear (x y : α) :
    evaluate I x y linear = I.add (I.add I.one x) y := by
  change I.add (I.mul I.one I.one)
    (I.add (I.mul (I.mul I.one x) I.one)
      (I.add (I.mul I.one (I.mul I.one y)) I.zero)) = _
  rw [I.mul_one, one_mul, I.mul_one, one_mul, one_mul, I.add_zero, I.add_assoc]

/-- The computed list product evaluates to the cube, using multiplication
soundness rather than a separately expanded algebraic identity. -/
theorem evaluate_expanded (x y : α) :
    evaluate I x y expanded = power I (I.add (I.add I.one x) y) 3 := by
  unfold expanded
  rw [evaluate_multiply, evaluate_multiply, evaluate_linear]
  change _ = I.mul (I.mul (I.mul I.one (I.add (I.add I.one x) y))
    (I.add (I.add I.one x) y)) (I.add (I.add I.one x) y)
  rw [one_mul]

/-- The independently multiplied cubic and the collected ten-row table have
the same value, by the core's explicit permutation certificate. -/
theorem evaluated_normalization (x y : α) :
    evaluate I x y expanded = evaluateTable I x y table :=
  (evaluate_perm I x y multiplication_normalizes).trans (evaluate_inflate I x y table)

/-- The full cubic identity certified by the core's multiplication and
permutation, valid for every explicitly supplied interpretation. -/
theorem cubic_certificate (x y : α) :
    power I (I.add (I.add I.one x) y) 3 = evaluateTable I x y table :=
  (evaluate_expanded I x y).symm.trans (evaluated_normalization I x y)

/-- An elementary multiplication-associativity proof avoids the `propext`
dependency of the standard-library proof in the pinned Lean version. -/
theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change (a * b) * c + a * b = a * (b * c + b)
    rw [Nat.mul_add, ih]

/-- A fully constructed model of the interpretation interface. -/
def natInterpretation : Interpretation Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  add_zero := Nat.add_zero
  mul_assoc := nat_mul_assoc
  mul_comm := Nat.mul_comm
  mul_one := Nat.mul_one
  mul_zero := Nat.mul_zero
  mul_add := Nat.mul_add

theorem nat_power (x n : Nat) : power natInterpretation x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change power natInterpretation x n * x = x ^ n * x
    exact congrArg (fun z => z * x) ih

/-- The generic certificate has a concrete natural-number specialization. -/
theorem nat_cubic_certificate (x y : Nat) :
    (1 + x + y) ^ 3 = evaluateTable natInterpretation x y table :=
  (nat_power (1 + x + y) 3).symm.trans (cubic_certificate natInterpretation x y)

end Concise.PolynomialSemanticsCore
