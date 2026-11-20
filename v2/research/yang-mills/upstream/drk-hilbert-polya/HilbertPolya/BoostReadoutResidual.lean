import HilbertPolya.ShiftedNumberMatching

/-!
The actual polynomial boost does not commute with the native complex-power
number readout. Its residual is calculated on every monomial and at the
vacuum. This provides an exponent-dependent transport defect using the
existing operators, without identifying that defect with an arithmetic
completion or imposing an extra condition on the reproductive datum.
-/

noncomputable section
namespace HilbertPolya.BoostReadoutResidual

open HilbertPolya.ReturnDilationCompatibility HilbertPolya.ShiftedNumberMatching
  HilbertPolya.ReturnMatchingReadout

/-- The native boost-number commutator, in the order `B W_s - W_s B`. -/
def residual (s : ℂ) : Core →ₗ[ℂ] Core :=
  boost.comp (numberReadout s) - (numberReadout s).comp boost

theorem numberReadout_basis (s : ℂ) (m n : ℕ) :
    numberReadout s (basis m n) = (numberValue (m,n)) ^ (-s) • basis m n := by
  simp [numberReadout, basis, Finsupp.linearCombination_single]

/-- The two degree changes compare adjacent native number weights. The
lowering coefficient is zero at `m = 0`, so the formula includes the vacuum. -/
theorem residual_basis (s : ℂ) (m n : ℕ) :
    residual s (basis m n) =
      (((m + n + 3 : ℕ) : ℂ) *
        ((numberValue (m,n)) ^ (-s) - (numberValue (m+1,n)) ^ (-s))) •
          basis (m+1) n -
      ((m : ℂ) *
        ((numberValue (m,n)) ^ (-s) - (numberValue (m-1,n)) ^ (-s))) •
          basis (m-1) n := by
  simp only [residual, LinearMap.sub_apply, LinearMap.comp_apply,
    numberReadout_basis, boost_basis, map_smul, map_sub, smul_smul]
  ext p
  simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
  ring

/-- At the vacuum the entire residual is a single first-degree mode. -/
theorem residual_vacuum (s : ℂ) :
    residual s (basis 0 0) =
      (3 * ((1 / 2 : ℂ) ^ (-s) - 1)) • basis 1 0 := by
  simpa [numberValue] using residual_basis s 0 0

theorem evaluated_residual_vacuum (s : ℂ) (z : Point) :
    evaluate (residual s (basis 0 0)) z =
      3 * ((1 / 2 : ℂ) ^ (-s) - 1) * z.1 := by
  rw [residual_vacuum, map_smul]
  simp [evaluate, basis, Finsupp.linearCombination_single, monomial]

/-- At exponent zero the readout is the identity, hence its residual vanishes. -/
theorem residual_zero : residual 0 = 0 := by
  apply Finsupp.lhom_ext
  intro p c
  rcases p with ⟨m,n⟩
  have h : residual 0 (basis m n) = 0 := by
    simp [residual_basis]
  have he : Finsupp.single (m,n) c = c • basis m n := by
    simp [basis]
  rw [he, map_smul, h]
  simp

/-- A concrete nonzero residual is already present at the real exponent two. -/
theorem residual_two_vacuum :
    residual 2 (basis 0 0) = (9 : ℂ) • basis 1 0 := by
  rw [residual_vacuum]
  norm_num [Complex.cpow_neg]

theorem residual_two_ne_zero : residual 2 ≠ 0 := by
  intro h
  have he := congrArg (fun L : Core →ₗ[ℂ] Core => L (basis 0 0) (1,0)) h
  dsimp only at he
  rw [residual_two_vacuum] at he
  norm_num [basis, Finsupp.single_apply] at he

end HilbertPolya.BoostReadoutResidual
