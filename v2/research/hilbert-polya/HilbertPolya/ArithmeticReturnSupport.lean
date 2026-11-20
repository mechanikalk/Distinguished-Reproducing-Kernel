import HilbertPolya.ReturnDilationCompatibility

/-!
The paired positive arithmetic readout uses even diagonal modes of the actual
polynomial section carrier. The existing quarter return fixes their entire
span. The existing boost has zero coefficient on every even diagonal mode
when applied to that span. These are support calculations, not an arithmetic
zero-to-spectrum identification or an additional reproductive requirement.
-/
noncomputable section
namespace HilbertPolya.ArithmeticReturnSupport

open HilbertPolya.ReturnDilationCompatibility

/-- Finite stages of the paired even-diagonal section expansion. -/
def evenExpansion : (ℕ →₀ ℂ) →ₗ[ℂ] Core :=
  Finsupp.linearCombination ℂ (fun r => basis (2*r) (2*r))

theorem return_even_basis (r : ℕ) :
    returnMap (basis (2*r) (2*r)) = basis (2*r) (2*r) := by
  simp [returnMap, basis, Finsupp.linearCombination_single, pow_mul]

/-- Every finite stage has return eigenvalue one, independently of its
coefficients or any arithmetic parameter used to choose them. -/
theorem return_evenExpansion : returnMap.comp evenExpansion = evenExpansion := by
  apply Finsupp.lhom_ext
  intro r c
  simp [evenExpansion, Finsupp.linearCombination_single, return_even_basis]

/-- Linear closure of fixed vectors cannot acquire a different return action. -/
theorem return_fixed_on_span {S : Set Core}
    (hS : ∀ f ∈ S, returnMap f = f) {f : Core}
    (hf : f ∈ Submodule.span ℂ S) : returnMap f = f := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact map_zero returnMap
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul a x _ hx => simp [map_smul, hx]

/-- The boost leaves the even-diagonal support, including at the vacuum
where the nominal lowering term vanishes. -/
theorem boost_even_basis_coefficient (r j : ℕ) :
    boost (basis (2*r) (2*r)) (2*j, 2*j) = 0 := by
  have hplus : (2*r+1, 2*r) ≠ (2*j, 2*j) := by
    intro h
    have hfirst := congrArg Prod.fst h
    omega
  cases r with
  | zero =>
    rw [boost_basis]
    simp [basis]
  | succ r =>
    have hminus : (2*(r+1)-1, 2*(r+1)) ≠ (2*j, 2*j) := by
      intro h
      have hfirst := congrArg Prod.fst h
      omega
    rw [boost_basis]
    simp [basis, hplus, hminus]

/-- No even-diagonal coefficient reappears after applying the native boost
to an arbitrary finite paired readout. -/
theorem boost_evenExpansion_coefficient (c : ℕ →₀ ℂ) (j : ℕ) :
    boost (evenExpansion c) (2*j, 2*j) = 0 := by
  induction c using Finsupp.induction with
  | zero => simp
  | @single_add a b c _ _ ih =>
    have hs : evenExpansion (Finsupp.single a b) = b • basis (2*a) (2*a) := by
      simp [evenExpansion, Finsupp.linearCombination_single]
    simp [map_add, hs, boost_even_basis_coefficient, ih]

/-- An injective realization into a pointwise fixed carrier represents only
the identity action. Orthogonality of the realized vectors does not alter this
intertwining calculation. -/
theorem identity_of_injective_fixed_realization
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (J : E →ₗ[ℂ] Core) (A : E →ₗ[ℂ] E) (hJ : Function.Injective J)
    (hfixed : returnMap.comp J = J)
    (htransport : J.comp A = returnMap.comp J) : A = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply hJ
  have h := LinearMap.congr_fun htransport x
  simpa only [LinearMap.comp_apply, LinearMap.id_apply,
    LinearMap.congr_fun hfixed x] using h

end HilbertPolya.ArithmeticReturnSupport
