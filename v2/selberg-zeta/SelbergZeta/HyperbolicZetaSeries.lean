import SelbergZeta.HyperbolicTerm
import SelbergZeta.GeometricExpansion

/-!
Exact matching of the explicit hyperbolic weight with the logarithmic derivative
of the scalar Euler product in its convergence domain. This identifies the
geometric series, not the Laplace spectrum or an analytic continuation of zeta.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SelbergZeta

def exponentialTransform (s : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(s - 1 / 2) * (t : ℂ))

theorem hyperbolic_exponential_weight (s : ℂ) (L t : ℝ) :
    (L / hyperbolicDenominator t) • exponentialTransform s t =
      (L : ℂ) * Complex.exp (-s * (t : ℂ)) / (1 - Complex.exp (-(t : ℂ))) := by
  have hd : (hyperbolicDenominator t : ℂ) =
      Complex.exp ((t : ℂ) / 2) * (1 - Complex.exp (-(t : ℂ))) := by
    simp only [hyperbolicDenominator, Complex.ofReal_sub, Complex.ofReal_exp,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    ring
  have he : exponentialTransform s t =
      Complex.exp ((t : ℂ) / 2) * Complex.exp (-s * (t : ℂ)) := by
    rw [exponentialTransform, ← Complex.exp_add]
    congr 1
    ring
  rw [Complex.real_smul, Complex.ofReal_div, hd, he]
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = ((L : ℂ) * Complex.exp (-s * (t : ℂ)) *
        (1 - Complex.exp (-(t : ℂ)))⁻¹) *
        ((Complex.exp ((t : ℂ) / 2))⁻¹ * Complex.exp ((t : ℂ) / 2)) := by
          simp only [div_eq_mul_inv]
          ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]

theorem hyperbolic_primitive_weight {P : Type*} (length : P → ℝ)
    (s : ℂ) (p : P) (m : ℕ) :
    (length p / hyperbolicDenominator ((m + 1) * length p)) •
      exponentialTransform s ((m + 1) * length p) = primitivePowerTerm length s p m := by
  rw [hyperbolic_exponential_weight]
  unfold primitivePowerTerm
  push_cast
  congr 2 <;> congr 1 <;> ring

theorem summable_norm_hyperbolic_weights {P : Type*} (length : P → ℝ) {a τ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hτ : Summable fun p ↦ Real.exp (-τ * length p))
    {s : ℂ} (hsτ : τ < s.re) (hs : 0 < s.re) :
    Summable (fun i : P × ℕ ↦ ‖(length i.1 /
      hyperbolicDenominator ((i.2 + 1) * length i.1)) •
      exponentialTransform s ((i.2 + 1) * length i.1)‖) := by
  simpa only [hyperbolic_primitive_weight] using
    summable_norm_primitivePowerTerms length ha hl hτ hsτ hs

/-- The exponential hyperbolic series equals Z'/Z, with absolute convergence proved. -/
theorem logDeriv_eulerProduct_hyperbolic_weights {P : Type*} (length : P → ℝ) {a τ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hτ : Summable fun p ↦ Real.exp (-τ * length p))
    {s : ℂ} (hsτ : τ < s.re) (hs : 0 < s.re) :
    logDeriv (eulerProduct length) s = ∑' p, ∑' m : ℕ,
      (length p / hyperbolicDenominator ((m + 1) * length p)) •
        exponentialTransform s ((m + 1) * length p) := by
  simpa only [hyperbolic_primitive_weight] using
    logDeriv_eulerProduct_primitivePowers length ha hl hτ hsτ hs

end SelbergZeta
