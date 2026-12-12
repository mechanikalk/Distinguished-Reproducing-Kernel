import Init

/-!
# Finite cubic normalization in Lean's core

A polynomial with natural coefficients is represented by a list of exponent
pairs: repeated pairs record multiplicity. `multiply` distributes every term
of one list over every term of the other and adds their exponents. Therefore
`expanded` computes all products in (1+x+y)^3, without a supplied coefficient
table. The table below is certified against that independent multiplication.

Finite arithmetic certificates use kernel reduction through `decide`;
the permutation certificate uses the inductive permutation constructors. No Mathlib,
classical choice, native evaluation, or additional axioms are introduced.
This is a finite algebraic fragment; the complex geometric bridge is separate.
-/

namespace Concise.CompactCubicCore

abbrev Exponent := Nat × Nat
abbrev Polynomial := List Exponent

/-- Distributive multiplication, retaining every summand. -/
def multiply (p q : Polynomial) : Polynomial :=
  p.flatMap fun a => q.map fun b => (a.1 + b.1, a.2 + b.2)

/-- The three summands of 1+x+y. -/
def linear : Polynomial := [(0, 0), (1, 0), (0, 1)]

/-- The full, uncollected cubic product. -/
def expanded : Polynomial := multiply (multiply linear linear) linear

/-- The proposed collected table, ordered by y-degree and then x-degree. -/
def table : List (Exponent × Nat) :=
  [((0, 0), 1), ((1, 0), 3), ((2, 0), 3), ((3, 0), 1),
   ((0, 1), 3), ((1, 1), 6), ((2, 1), 3),
   ((0, 2), 3), ((1, 2), 3), ((0, 3), 1)]

/-- Restore a collected table to the polynomial's multiplicity representation. -/
def inflate (t : List (Exponent × Nat)) : Polynomial :=
  t.flatMap fun term => List.replicate term.2 term.1

/-- All candidate exponents in the degree-three bounding square. -/
def candidates : List Exponent :=
  (List.range 4).flatMap fun y => (List.range 4).map fun x => (x, y)

/-- Structural multiplicity, independent of generic counting-library proofs. -/
def multiplicity (e : Exponent) : Polynomial → Nat
  | [] => 0
  | a :: p => (if a = e then 1 else 0) + multiplicity e p

private theorem move_front (a : Exponent) (pre : Polynomial) {post : Polynomial} :
    (pre ++ a :: post).Perm (a :: (pre ++ post)) := by
  induction pre with
  | nil => exact List.Perm.refl _
  | cons b pre ih => exact (List.Perm.cons b ih).trans (List.Perm.swap a b _)

private theorem multiplicity_perm {p q : Polynomial} (h : p.Perm q) (e : Exponent) :
    multiplicity e p = multiplicity e q := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (fun n => (if a = e then 1 else 0) + n) ih
  | swap a b p => exact Nat.add_left_comm _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Collect coefficients by counting the actual distributed product. -/
def normalized : List (Exponent × Nat) :=
  (candidates.filter fun e => 0 < multiplicity e expanded).map fun e => (e, multiplicity e expanded)

theorem expanded_length : expanded.length = 27 := by decide

theorem table_length : table.length = 10 := by decide

/-- This is a normalization certificate for the computed product, rather
than a restatement of the table's chosen entries. -/
theorem normalization : normalized = table := by decide

/-- Every distributed product appears with exactly its multiplicity in the
collected table. This also certifies that normalization omitted no exponent. -/
theorem multiplication_normalizes : expanded.Perm (inflate table) := by
  refine List.Perm.cons _ ?_
  refine List.Perm.cons _ ?_
  refine (move_front (1, 0) [(0, 1)]).trans (List.Perm.cons _ ?_)
  refine (move_front (1, 0) [(0, 1), (2, 0), (1, 1), (0, 1), (1, 1), (0, 2)]).trans (List.Perm.cons _ ?_)
  refine (move_front (2, 0) [(0, 1)]).trans (List.Perm.cons _ ?_)
  refine (move_front (2, 0) [(0, 1), (1, 1), (0, 1), (1, 1), (0, 2)]).trans (List.Perm.cons _ ?_)
  refine (move_front (2, 0) [(0, 1), (1, 1), (0, 1), (1, 1), (0, 2), (1, 1)]).trans (List.Perm.cons _ ?_)
  refine (move_front (3, 0) [(0, 1), (1, 1), (0, 1), (1, 1), (0, 2), (1, 1)]).trans (List.Perm.cons _ ?_)
  refine List.Perm.cons _ ?_
  refine (move_front (0, 1) [(1, 1)]).trans (List.Perm.cons _ ?_)
  refine (move_front (0, 1) [(1, 1), (1, 1), (0, 2), (1, 1), (2, 1), (1, 1), (2, 1), (1, 2)]).trans (List.Perm.cons _ ?_)
  refine List.Perm.cons _ ?_
  refine List.Perm.cons _ ?_
  refine (move_front (1, 1) [(0, 2)]).trans (List.Perm.cons _ ?_)
  refine (move_front (1, 1) [(0, 2), (2, 1)]).trans (List.Perm.cons _ ?_)
  refine (move_front (1, 1) [(0, 2), (2, 1), (2, 1), (1, 2)]).trans (List.Perm.cons _ ?_)
  refine (move_front (1, 1) [(0, 2), (2, 1), (2, 1), (1, 2), (0, 2)]).trans (List.Perm.cons _ ?_)
  refine (move_front (2, 1) [(0, 2)]).trans (List.Perm.cons _ ?_)
  refine (move_front (2, 1) [(0, 2)]).trans (List.Perm.cons _ ?_)
  refine (move_front (2, 1) [(0, 2), (1, 2), (0, 2)]).trans (List.Perm.cons _ ?_)
  refine List.Perm.cons _ ?_
  refine (move_front (0, 2) [(1, 2)]).trans (List.Perm.cons _ ?_)
  refine (move_front (0, 2) [(1, 2), (1, 2)]).trans (List.Perm.cons _ ?_)
  refine List.Perm.cons _ ?_
  refine List.Perm.cons _ ?_
  refine List.Perm.cons _ ?_
  refine List.Perm.cons _ ?_
  exact List.Perm.nil

/-- Equality of every coefficient, including exponents outside the table. -/
theorem coefficient_complete (e : Exponent) :
    multiplicity e expanded = multiplicity e (inflate table) :=
  multiplicity_perm multiplication_normalizes e

/-- The table has ten distinct monomials. -/
theorem distinct_exponents : (table.map Prod.fst).Nodup := by decide

/-- All 27 occurrences lie in the total-degree-three triangle. -/
theorem total_degree_bound :
    expanded.all (fun e => decide (e.1 + e.2 ≤ 3)) = true := by decide

/-- The table contains every exponent of total degree at most three in its
bounding square, with no additional exponent. -/
theorem support_exact :
    table.map Prod.fst = candidates.filter (fun e => e.1 + e.2 ≤ 3) := by decide

/-- The ordered exponents used to compare with the existing ten-mode model. -/
def exponent (i : Fin 10) : Exponent := (table.get i).1

/-- A coefficient is calculated by multiplication and counting, not read
from the expected coefficient column. -/
def coefficient (i : Fin 10) : Nat := multiplicity (exponent i) expanded

theorem coefficient_table : ∀ i : Fin 10, coefficient i = (table.get i).2 := by decide

theorem coefficients_positive : ∀ i : Fin 10, 0 < coefficient i := by decide

end Concise.CompactCubicCore


#print axioms Concise.CompactCubicCore.move_front
#print axioms Concise.CompactCubicCore.multiplicity_perm
#print axioms Concise.CompactCubicCore.expanded_length
#print axioms Concise.CompactCubicCore.table_length
#print axioms Concise.CompactCubicCore.normalization
#print axioms Concise.CompactCubicCore.multiplication_normalizes
#print axioms Concise.CompactCubicCore.coefficient_complete
#print axioms Concise.CompactCubicCore.distinct_exponents
#print axioms Concise.CompactCubicCore.total_degree_bound
#print axioms Concise.CompactCubicCore.support_exact
#print axioms Concise.CompactCubicCore.coefficient_table
#print axioms Concise.CompactCubicCore.coefficients_positive
