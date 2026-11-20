import HilbertPolya.ReturnMatchingReadout
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
The actual quarter pullback on the full polynomial core and its algebraic
relation to the weighted noncompact boost differential. The latter is
specified here by its calculated monomial formula; these results concern
that differential, and do not identify it with the discrete return.
-/
noncomputable section
namespace HilbertPolya.ReturnDilationCompatibility

open HilbertPolya.ReturnMatchingReadout

abbrev Core := (ℕ × ℕ) →₀ ℂ

def basis (m n : ℕ) : Core := Finsupp.single (m,n) 1

def evaluate : Core →ₗ[ℂ] (Point → ℂ) :=
  Finsupp.linearCombination ℂ (fun p => monomial p.1 p.2)

def returnMap : Core →ₗ[ℂ] Core :=
  Finsupp.linearCombination ℂ (fun p => (-1 : ℂ)^p.1 • basis p.2 p.1)

def halfReturn : Core →ₗ[ℂ] Core :=
  Finsupp.linearCombination ℂ (fun p => (-1 : ℂ)^(p.1+p.2) • basis p.1 p.2)

def quarterPullback : (Point → ℂ) →ₗ[ℂ] (Point → ℂ) where
  toFun f := fun z => f (quarter z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluate_return : evaluate.comp returnMap = quarterPullback.comp evaluate := by
  apply Finsupp.lhom_ext
  intro p c
  rcases p with ⟨m,n⟩
  ext z
  simp [evaluate, returnMap, basis, quarterPullback,
    Finsupp.linearCombination_single, monomial_quarter, mul_assoc]

theorem return_twice : returnMap.comp returnMap = halfReturn := by
  apply Finsupp.lhom_ext
  intro p c
  rcases p with ⟨m,n⟩
  simp [returnMap, halfReturn, basis, Finsupp.linearCombination_single,
    pow_add, mul_comm, mul_assoc]

theorem halfReturn_twice : halfReturn.comp halfReturn = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro p c
  rcases p with ⟨m,n⟩
  have hs : (-1 : ℂ)^(m+n) * (-1 : ℂ)^(m+n) = 1 := by
    rw [← mul_pow]
    norm_num
  simp [halfReturn, basis, Finsupp.linearCombination_single, mul_assoc, hs]

/-- The polynomial differential of the degree-three weighted boost in the
first coordinate: `(z₀²-1)∂₀ + z₀z₁∂₁ + 3z₀`. -/
def boost : Core →ₗ[ℂ] Core :=
  Finsupp.linearCombination ℂ (fun p =>
    ((p.1+p.2+3 : ℕ) : ℂ) • basis (p.1+1) p.2 -
      (p.1 : ℂ) • basis (p.1-1) p.2)

theorem boost_basis (m n : ℕ) :
    boost (basis m n) = ((m+n+3 : ℕ) : ℂ) • basis (m+1) n -
      (m : ℂ) • basis (m-1) n := by
  simp [boost, basis, Finsupp.linearCombination_single]

theorem return_vacuum : returnMap (basis 0 0) = basis 0 0 := by
  simp [returnMap, basis, Finsupp.linearCombination_single]

theorem boost_vacuum : boost (basis 0 0) = (3 : ℂ) • basis 1 0 := by
  simp [boost_basis]

theorem return_boost_vacuum :
    returnMap (boost (basis 0 0)) = (-3 : ℂ) • basis 0 1 := by
  rw [boost_vacuum]
  simp [returnMap, basis, Finsupp.linearCombination_single]

/-- The boost differential and actual quarter pullback are distinct,
noncommuting directions in the same polynomial realization. -/
theorem return_boost_noncommute :
    returnMap.comp boost ≠ boost.comp returnMap := by
  intro h
  have hc := congrArg (fun L : Core →ₗ[ℂ] Core => L (basis 0 0) (0,1)) h
  simp only [LinearMap.comp_apply] at hc
  rw [return_boost_vacuum, return_vacuum, boost_vacuum] at hc
  norm_num [basis, Finsupp.single_apply] at hc

theorem evaluated_return_boost_vacuum (z : Point) :
    evaluate (returnMap (boost (basis 0 0))) z = -3 * z.2 := by
  rw [return_boost_vacuum]
  simp [evaluate, basis, Finsupp.linearCombination_single, monomial]

theorem evaluated_boost_return_vacuum (z : Point) :
    evaluate (boost (returnMap (basis 0 0))) z = 3 * z.1 := by
  rw [return_vacuum, boost_vacuum]
  simp [evaluate, basis, Finsupp.linearCombination_single, monomial]

/-- A half return reverses the boost differential on every polynomial. -/
theorem halfReturn_boost : halfReturn.comp boost = -(boost.comp halfReturn) := by
  apply Finsupp.lhom_ext
  intro p c
  rcases p with ⟨m,n⟩
  cases m with
  | zero =>
    ext j
    simp [halfReturn, boost, basis, Finsupp.linearCombination_single,
      pow_add, Finsupp.single_apply]
    split_ifs <;> ring
  | succ m =>
    ext j
    simp [halfReturn, boost, basis, Finsupp.linearCombination_single,
      pow_add, pow_succ, Finsupp.single_apply]
    split_ifs <;> ring

theorem halfReturn_eigen_of_return_eigen (f : Core) (ell : ℂ)
    (hR : returnMap f = ell • f) : halfReturn f = ell^2 • f := by
  calc
    halfReturn f = returnMap (returnMap f) :=
      (LinearMap.congr_fun return_twice f).symm
    _ = ell^2 • f := by rw [hR, map_smul, hR]; simp [smul_smul, pow_two]

theorem halfReturn_reverses_boost_eigenvalue (f : Core) (β : ℂ)
    (hB : boost f = β • f) : boost (halfReturn f) = (-β) • halfReturn f := by
  have h := LinearMap.congr_fun halfReturn_boost f
  change halfReturn (boost f) = -(boost (halfReturn f)) at h
  have hn := congrArg Neg.neg h
  simpa [hB, map_smul] using hn.symm

/-- Nonzero boost frequency cannot share an eigenvector with the actual
quarter return on its polynomial core. This is a relation between these
two operators, not an obstruction to the reproductive construction. -/
theorem no_common_eigenvector (f : Core) (ell β : ℂ)
    (hR : returnMap f = ell • f) (hB : boost f = β • f) (hβ : β ≠ 0) :
    f = 0 := by
  have hP := halfReturn_eigen_of_return_eigen f ell hR
  by_cases hell : ell = 0
  · have hinv := LinearMap.congr_fun halfReturn_twice f
    change halfReturn (halfReturn f) = f at hinv
    rw [hP, hell, zero_pow (by omega), zero_smul, map_zero] at hinv
    exact hinv.symm
  · have hanti := LinearMap.congr_fun halfReturn_boost f
    change halfReturn (boost f) = -(boost (halfReturn f)) at hanti
    rw [hB, map_smul, hP, map_smul, hB] at hanti
    ext p
    have hc := congrArg (fun v : Core => v p) hanti
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.neg_apply] at hc
    have hz : (2 * β * ell^2) * f p = 0 := by linear_combination hc
    have hn : 2 * β * ell^2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hβ)
      (pow_ne_zero _ hell)
    exact (mul_eq_zero.mp hz).resolve_left hn

end HilbertPolya.ReturnDilationCompatibility
