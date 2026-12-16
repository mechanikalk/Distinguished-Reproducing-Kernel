import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
The first and second coefficient jets of the actual mixed (1,2) cubic
substitution determine all twenty source coefficients. The four forms are
the rows of R(q)=[[I,M(q)],[-M(q)*,I]], with q=(z,w) and its conjugates
kept as formal coordinates. The proof computes the coefficients of their
literal cubic products, rather than assuming a full-rank matrix. The four
linear forms are proved equal to their three-term descriptions. A generic
coefficient theorem then reduces each cubic product to 27 integer terms;
the resulting finite coefficient table is checked by the Lean kernel.

This is an algebraic coefficient-jet statement. It does not infer that the
full reproductive datum requires a constant section, classify other value
representations, or identify an arbitrary presentation with this evaluator.
-/
noncomputable section
namespace Drk.FPL.CompactMixedCoefficientJets
open MvPolynomial
open scoped BigOperators

private abbrev Exp := Fin 8 → ℕ

private def vector (e : Exp) : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm e

private def form (e : Fin 3 → Exp) (c : Fin 3 → ℤ) : MvPolynomial (Fin 8) ℤ :=
  ∑ i, monomial (vector (e i)) (c i)

private def tripleCoefficient (e f g : Fin 3 → Exp) (a b c : Fin 3 → ℤ) (t : Exp) : ℤ :=
  ∑ k, ∑ j, ∑ i, if ∀ x, e i x + f j x + g k x = t x then a i * b j * c k else 0

private theorem coefficient_triple (e f g : Fin 3 → Exp) (a b c : Fin 3 → ℤ) (t : Exp) :
    coeff (vector t) (form e a * form f b * form g c) = tripleCoefficient e f g a b c t := by
  classical
  simp only [form, Finset.sum_mul, Finset.mul_sum, coeff_sum, monomial_mul,
    coeff_monomial, tripleCoefficient]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext k
  congr 1
  exact propext (by simp [vector, Finsupp.ext_iff])


-- Review role: SUPPORT | CompactMixedCoefficientJets.cubicRow
def cubicRow : Fin 6 → MvPolynomial (Fin 8) ℤ :=
  ![(X 1 - X 2 * X 7 + X 3 * X 6) * (-X 0 * X 7 - X 1 * X 4 + X 3) ^ 2, (X 1 - X 2 * X 7 + X 3 * X 6) * (-X 0 * X 6 + X 1 * X 5 + X 2) * (-X 0 * X 7 - X 1 * X 4 + X 3), (X 1 - X 2 * X 7 + X 3 * X 6) * (-X 0 * X 6 + X 1 * X 5 + X 2) ^ 2, (X 0 + X 2 * X 4 + X 3 * X 5) * (-X 0 * X 7 - X 1 * X 4 + X 3) ^ 2, (X 0 + X 2 * X 4 + X 3 * X 5) * (-X 0 * X 6 + X 1 * X 5 + X 2) * (-X 0 * X 7 - X 1 * X 4 + X 3), (X 0 + X 2 * X 4 + X 3 * X 5) * (-X 0 * X 6 + X 1 * X 5 + X 2) ^ 2]

-- Review role: SUPPORT | CompactMixedCoefficientJets.sourceExponent
def sourceExponent : Fin 20 → Fin 4 → ℕ :=
  ![![0, 0, 0, 3], ![0, 0, 1, 2], ![0, 0, 2, 1], ![0, 0, 3, 0], ![0, 1, 0, 2], ![0, 1, 1, 1], ![0, 1, 2, 0], ![0, 2, 0, 1], ![0, 2, 1, 0], ![0, 3, 0, 0], ![1, 0, 0, 2], ![1, 0, 1, 1], ![1, 0, 2, 0], ![1, 1, 0, 1], ![1, 1, 1, 0], ![1, 2, 0, 0], ![2, 0, 0, 1], ![2, 0, 1, 0], ![2, 1, 0, 0], ![3, 0, 0, 0]]

-- Review role: SUPPORT | CompactMixedCoefficientJets.selectedRow
def selectedRow : Fin 20 → Fin 6 :=
  ![0, 0, 1, 2, 3, 4, 0, 0, 0, 1, 1, 1, 3, 4, 0, 1, 1, 2, 0, 0]

-- Review role: SUPPORT | CompactMixedCoefficientJets.labelExponent
def labelExponent : Fin 20 → Fin 4 → ℕ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 0, 1, 0], ![2, 0, 0, 0], ![0, 0, 0, 2], ![0, 0, 1, 1], ![1, 0, 0, 1], ![0, 0, 0, 2], ![1, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 0, 2], ![1, 0, 0, 1]]

private def exponent (i j : Fin 20) : Fin 8 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    ![sourceExponent j 0, sourceExponent j 1, sourceExponent j 2, sourceExponent j 3,
      labelExponent i 0, labelExponent i 1, labelExponent i 2, labelExponent i 3]

-- Review role: SUPPORT | CompactMixedCoefficientJets.coefficientMatrix
def coefficientMatrix (i j : Fin 20) : ℤ :=
  coeff (exponent i j) (cubicRow (selectedRow i))

-- Review role: SUPPORT | CompactMixedCoefficientJets.calculatedMatrix
def calculatedMatrix : Matrix (Fin 20) (Fin 20) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]]


private def termExponent : Fin 4 → Fin 3 → Exp := ![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 0]], ![![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 1, 0]], ![![1, 0, 0, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]], ![![1, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]]]
private def termCoefficient : Fin 4 → Fin 3 → ℤ :=
  ![![1,1,1], ![1,-1,1], ![-1,1,1], ![-1,-1,1]]
private def linearForm : Fin 4 → MvPolynomial (Fin 8) ℤ :=
  ![X 0 + X 2 * X 4 + X 3 * X 5,
    X 1 - X 2 * X 7 + X 3 * X 6,
    -X 0 * X 6 + X 1 * X 5 + X 2,
    -X 0 * X 7 - X 1 * X 4 + X 3]
private def formRow (k : Fin 4) := form (termExponent k) (termCoefficient k)
private theorem finite_monomial (a : Fin 8 → ℕ) (n : ℤ) :
    (monomial (Finsupp.equivFunOnFinite.symm a) n : MvPolynomial (Fin 8) ℤ) =
      C n * ∏ i, X i ^ a i := by
  rw [monomial_eq, Finsupp.prod_fintype]
  · rfl
  · intro i
    exact pow_zero _
private theorem formRow_eq (k : Fin 4) : formRow k = linearForm k := by
  fin_cases k <;>
    norm_num [formRow, form, vector, termExponent, termCoefficient, linearForm,
      Fin.sum_univ_succ, finite_monomial, Fin.prod_univ_succ, Fin.succ] <;> ring!
private def rowFactors : Fin 6 → Fin 3 → Fin 4 :=
  ![![1,3,3], ![1,2,3], ![1,2,2], ![0,3,3], ![0,2,3], ![0,2,2]]
private theorem cubic_from_forms (k : Fin 6) :
    cubicRow k = formRow (rowFactors k 0) * formRow (rowFactors k 1) *
      formRow (rowFactors k 2) := by
  fin_cases k <;> simp [cubicRow, rowFactors, formRow_eq, linearForm, pow_two, mul_assoc]
private def target (i j : Fin 20) : Exp :=
  ![sourceExponent j 0, sourceExponent j 1, sourceExponent j 2, sourceExponent j 3,
    labelExponent i 0, labelExponent i 1, labelExponent i 2, labelExponent i 3]
private def computedMatrix (i j : Fin 20) : ℤ :=
  tripleCoefficient
    (termExponent (rowFactors (selectedRow i) 0))
    (termExponent (rowFactors (selectedRow i) 1))
    (termExponent (rowFactors (selectedRow i) 2))
    (termCoefficient (rowFactors (selectedRow i) 0))
    (termCoefficient (rowFactors (selectedRow i) 1))
    (termCoefficient (rowFactors (selectedRow i) 2)) (target i j)
private theorem coeff_eq_computed (i j : Fin 20) :
    coefficientMatrix i j = computedMatrix i j := by
  unfold coefficientMatrix
  rw [cubic_from_forms]
  exact coefficient_triple _ _ _ _ _ _ _
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem computed_correct : ∀ i j, computedMatrix i j = calculatedMatrix i j := by
  decide
-- Review role: MAIN | CompactMixedCoefficientJets.coefficient_matrix_calculated
theorem coefficient_matrix_calculated : coefficientMatrix = calculatedMatrix := by
  funext i j
  exact (coeff_eq_computed i j).trans (computed_correct i j)

-- Review role: SUPPORT | CompactMixedCoefficientJets.jet
def jet (c : Fin 20 → ℂ) (i : Fin 20) : ℂ :=
  ∑ j, (coefficientMatrix i j : ℂ) * c j

/-- Only nonconstant coefficients of total label degree one or two occur. -/
-- Review role: BRIDGE | CompactMixedCoefficientJets.selected_orders
theorem selected_orders (i : Fin 20) :
    (∑ k, labelExponent i k) = 1 ∨ (∑ k, labelExponent i k) = 2 := by
  fin_cases i <;> norm_num [labelExponent, Fin.sum_univ_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- A section with vanishing selected first and second coefficient jets
has zero source content. No norm, measure or scalar-line premise is used. -/
-- Review role: MAIN | CompactMixedCoefficientJets.eq_zero_of_jet_zero
theorem eq_zero_of_jet_zero (c : Fin 20 → ℂ) (h : ∀ i, jet c i = 0) : c = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  have h11 := h 11
  have h12 := h 12
  have h13 := h 13
  have h14 := h 14
  have h15 := h 15
  have h16 := h 16
  have h17 := h 17
  have h18 := h 18
  have h19 := h 19
  simp only [jet, coefficient_matrix_calculated] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  change (∑ j : Fin 20, (((![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h0
  change (∑ j : Fin 20, (((![0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h1
  change (∑ j : Fin 20, (((![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h2
  change (∑ j : Fin 20, (((![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h3
  change (∑ j : Fin 20, (((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h4
  change (∑ j : Fin 20, (((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h5
  change (∑ j : Fin 20, (((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h6
  change (∑ j : Fin 20, (((![0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h7
  change (∑ j : Fin 20, (((![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h8
  change (∑ j : Fin 20, (((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h9
  change (∑ j : Fin 20, (((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h10
  change (∑ j : Fin 20, (((![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h11
  change (∑ j : Fin 20, (((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h12
  change (∑ j : Fin 20, (((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h13
  change (∑ j : Fin 20, (((![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h14
  change (∑ j : Fin 20, (((![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h15
  change (∑ j : Fin 20, (((![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h16
  change (∑ j : Fin 20, (((![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h17
  change (∑ j : Fin 20, (((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h18
  change (∑ j : Fin 20, (((![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0] : Fin 20 → ℤ) j : ℤ) : ℂ) * c j) = 0 at h19
  norm_num [Fin.sum_univ_succ, Fin.succ] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  funext j
  change c j = 0
  fin_cases j
  · exact h0
  · change c 1 = 0
    linear_combination (-1 / 3 : ℂ) * h14 + (2 / 3 : ℂ) * h16
  · linear_combination (-2 / 3 : ℂ) * h15 + (1 / 3 : ℂ) * h17
  · linear_combination h3
  · linear_combination h7
  · linear_combination (1 / 2 : ℂ) * h19 - h13
  · linear_combination (1 / 1 : ℂ) * h11
  · linear_combination h1
  · linear_combination h2
  · linear_combination (1 / 1 : ℂ) * h8
  · linear_combination h6
  · linear_combination (-1 / 2 : ℂ) * h10 + (1 / 2 : ℂ) * h18
  · linear_combination (1 / 1 : ℂ) * h9
  · linear_combination (-1 / 3 : ℂ) * h14 + (-1 / 3 : ℂ) * h16
  · linear_combination (-1 / 3 : ℂ) * h15 + (-1 / 3 : ℂ) * h17
  · linear_combination h13
  · linear_combination h4
  · linear_combination h5
  · linear_combination (1 / 1 : ℂ) * h10
  · linear_combination (1 / 1 : ℂ) * h12

/-- The calculated first/second coefficient readout is injective on the
entire twenty-dimensional source coefficient space. -/
-- Review role: MAIN | CompactMixedCoefficientJets.jet_injective
theorem jet_injective : Function.Injective jet := by
  intro c d h
  have hz : jet (c - d) = 0 := by
    funext i
    simp only [jet, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
    exact sub_eq_zero.mpr (congrFun h i)
  have he := eq_zero_of_jet_zero (c - d) (fun i => congrFun hz i)
  exact sub_eq_zero.mp he

end Drk.FPL.CompactMixedCoefficientJets
