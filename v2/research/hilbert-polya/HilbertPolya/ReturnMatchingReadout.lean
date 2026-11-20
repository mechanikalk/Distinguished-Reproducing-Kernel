import HilbertPolya.NativeArithmeticReadout
import Drk.Papers.NoFreeParameters.ReproductiveSpecificationSymmetry
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
Actual quarter pullback on arbitrary monomials, its centrally corrected
involutions, and finite signed traces. Infinite analytic identities and
zero-location statements are not asserted here. The final theorems record
that the existing full specification admits arbitrary section content;
no matching projector or new datum requirement is inserted.
-/
noncomputable section
namespace HilbertPolya.ReturnMatchingReadout

abbrev Point := ℂ × ℂ

def monomial (m n : ℕ) (z : Point) : ℂ := z.1 ^ m * z.2 ^ n

def quarter (z : Point) : Point := (-z.2, z.1)

def corrected (a : ℂ) (z : Point) : Point := (-a * z.2, a * z.1)

theorem monomial_quarter (m n : ℕ) (z : Point) :
    monomial m n (quarter z) = (-1 : ℂ)^m * monomial n m z := by
  change (-z.2)^m * z.1^n = (-1 : ℂ)^m * (z.1^n * z.2^m)
  rw [neg_pow]
  ring

theorem quarter_four (z : Point) : quarter (quarter (quarter (quarter z))) = z := by
  cases z
  simp [quarter]

theorem monomial_corrected (m n : ℕ) (a : ℂ) (z : Point) :
    monomial m n (corrected a z) = (-a)^m * a^n * monomial n m z := by
  simp only [monomial, corrected, mul_pow]
  ring

theorem corrected_twice (a : ℂ) (z : Point) :
    corrected a (corrected a z) = (-a^2 * z.1, -a^2 * z.2) := by
  apply Prod.ext <;> simp only [corrected] <;> ring

/-- Involutivity forces the compensating scalar square, not a chosen root. -/
theorem corrected_involutive_iff (a : ℂ) :
    Function.Involutive (corrected a) ↔ a^2 = -1 := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst (h (1, 0))
    rw [corrected_twice] at h₁
    dsimp at h₁
    linear_combination -h₁
  · intro h z
    rw [corrected_twice, h]
    simp

theorem corrected_two_choices (a : ℂ) (ha : a^2 = -1) :
    a = Complex.I ∨ a = -Complex.I := by
  have h : (a - Complex.I) * (a + Complex.I) = 0 := by
    calc
      _ = a^2 - Complex.I^2 := by ring
      _ = 0 := by rw [ha, Complex.I_sq]; ring
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- Both possible involutive phase corrections give the same diagonal weight. -/
theorem corrected_diagonal_weight (a : ℂ) (ha : a^2 = -1) (m : ℕ) :
    (-a)^m * a^m = 1 := by
  rw [← mul_pow]
  have h : -a * a = 1 := by
    calc
      -a * a = -(a^2) := by ring
      _ = 1 := by rw [ha]; ring
  rw [h, one_pow]

/-- Exact coefficient matrix on a square of modes, closed under return. -/
def modeMatrix (d : ℕ) (a : ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun row col => if row = (col.2, col.1) then (-a)^col.1.val * a^col.2.val else 0

theorem modeMatrix_diagonal (d : ℕ) (a : ℂ) (ha : a^2 = -1)
    (m n : Fin d) : modeMatrix d a (m,n) (m,n) = if m = n then 1 else 0 := by
  by_cases h : m = n
  · subst n
    simp [modeMatrix, corrected_diagonal_weight a ha]
  · simp [modeMatrix, h]

/-- Finite trace with heat weights. This is not an infinite operator trace. -/
def finiteHeatTrace (d : ℕ) (a q : ℂ) : ℂ :=
  ∑ p : Fin d × Fin d, modeMatrix d a p p * q^(p.1.val + p.2.val + 2)

theorem corrected_finite_trace (d : ℕ) (a q : ℂ) (ha : a^2 = -1) :
    finiteHeatTrace d a q = ∑ m : Fin d, q^(2 * (m.val + 1)) := by
  unfold finiteHeatTrace
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro m _
  simp_rw [modeMatrix_diagonal d a ha]
  simp only [ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  omega

/-- The unmodified actual quarter return retains alternating diagonal phases. -/
theorem quarter_finite_trace (d : ℕ) (q : ℂ) :
    finiteHeatTrace d 1 q = ∑ m : Fin d, (-1 : ℂ)^m.val * q^(2 * (m.val + 1)) := by
  unfold finiteHeatTrace modeMatrix
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro m _
  simp only [one_pow, mul_one]
  have h (n : Fin d) : ((m,n) = (n,m)) ↔ m = n := by simp [Prod.mk.injEq, eq_comm]
  simp_rw [h, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 2
  omega

/-- The raw return readout is Fermi; the corrected one is Bose. -/
def fermiProfile (q : ℝ) : ℝ := q / (1 + q)

theorem fermi_from_bose (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Drk.FPL.NativeArithmeticReadout.boseProfile q -
      2 * Drk.FPL.NativeArithmeticReadout.boseProfile (q^2) = fermiProfile q := by
  obtain ⟨h1, h2, _, hp, _⟩ := Drk.FPL.NativeArithmeticReadout.denominators_positive q hq hq1
  unfold Drk.FPL.NativeArithmeticReadout.boseProfile fermiProfile
  field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt hp]
  ring

open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
  Drk.FPL.ReproductiveSpecificationSymmetry

/-- The full existing admitted state keeps arbitrary section content. -/
theorem admitted_replace_content {compact : Bool} {Index : Type*}
    (s : State compact Index) (c : Index → Drk.FPL.GlobalReturnSuccessor.sectionSpan compact) :
    GluedAdmitted compact Index {s with content := c} ↔ GluedAdmitted compact Index s :=
  Iff.rfl

/-- Arbitrary replaced content still satisfies the unique reproductive specification. -/
theorem specification_for_any_content {compact : Bool} {Index : Type*}
    (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (c : Index → Drk.FPL.GlobalReturnSuccessor.sectionSpan compact) :
    Specification {s with content := c}
      (gluedKernel compact Index {s with content := c},
        (gluedProposal compact Index).successor {s with content := c}) :=
  actual_output_satisfies ((admitted_replace_content s c).mpr hs)

end HilbertPolya.ReturnMatchingReadout
