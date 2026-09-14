import Mathlib.RingTheory.PowerSeries.Derivative
import SpectralCompatibility

/-! Explicit construction of the manuscript's kernel-metric radial response.
The coefficients solve the differential expression at every order. This is
not an assigned eigenvalue on an abstract arithmetic basis. Formal series
identities do not assert a Hilbert completion or a pair-valued DRK event. -/

namespace CompactDualKernelRoot

open PowerSeries
open CompactDualSpectrum (ArithmeticRoot casimir criticalStrip)

/-- Coefficients in y = eps*x/(1+eps*x), forced by C F = lambda F and F(0)=1. -/
noncomputable def radialCoefficient (lambda : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => (((n : ℂ) * (n + 2) - lambda) * radialCoefficient lambda n) /
      ((n + 1) * (n + 2))

noncomputable def radialResponse (s : ℂ) : PowerSeries ℂ :=
  mk (radialCoefficient (casimir s))

noncomputable def eulerDerivative (f : PowerSeries ℂ) : PowerSeries ℂ :=
  X * derivative ℂ f

/-- -[y(1-y) F'' + (2-3y) F'], written with E=y*d/dy. -/
noncomputable def bandCasimir (f : PowerSeries ℂ) : PowerSeries ℂ :=
  eulerDerivative (eulerDerivative f) + (2 : ℂ) • eulerDerivative f -
    derivative ℂ (eulerDerivative f) - derivative ℂ f

theorem coeff_eulerDerivative (f : PowerSeries ℂ) (n : ℕ) :
    coeff n (eulerDerivative f) = (n : ℂ) * coeff n f := by
  cases n with
  | zero => simp [eulerDerivative]
  | succ n => simp [eulerDerivative, coeff_succ_X_mul, coeff_derivative, mul_comm]

theorem coeff_bandCasimir (f : PowerSeries ℂ) (n : ℕ) :
    coeff n (bandCasimir f) = (n : ℂ) * (n + 2) * coeff n f -
      (n + 1) * (n + 2) * coeff (n + 1) f := by
  simp only [bandCasimir, map_sub, map_add, map_smul, coeff_eulerDerivative,
    coeff_derivative, smul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

private theorem recurrence_denominator_ne_zero (n : ℕ) :
    ((n : ℂ) + 1) * (n + 2) ≠ 0 := by
  have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have h2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
  exact mul_ne_zero h1 h2

theorem radialCoefficient_recurrence (lambda : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * (n + 2) * radialCoefficient lambda (n + 1) =
      ((n : ℂ) * (n + 2) - lambda) * radialCoefficient lambda n := by
  rw [radialCoefficient]
  exact mul_div_cancel₀ _ (recurrence_denominator_ne_zero n)

theorem radialResponse_casimir (s : ℂ) :
    bandCasimir (radialResponse s) = casimir s • radialResponse s := by
  ext n
  simp only [coeff_bandCasimir, radialResponse, coeff_mk, map_smul, smul_eq_mul]
  rw [radialCoefficient_recurrence]
  ring

theorem radialResponse_normalized (s : ℂ) : coeff 0 (radialResponse s) = 1 := by
  simp [radialResponse, radialCoefficient]

theorem radialResponse_ne_zero (s : ℂ) : radialResponse s ≠ 0 := by
  intro h
  have h0 := congrArg (coeff 0) h
  simp [radialResponse_normalized] at h0

/-- The normalized full formal solution is unique, not just its first few jets. -/
theorem radialResponse_unique (s : ℂ) (f : PowerSeries ℂ)
    (h0 : coeff 0 f = 1) (hC : bandCasimir f = casimir s • f) :
    f = radialResponse s := by
  ext n
  induction n with
  | zero => simpa [radialResponse_normalized] using h0
  | succ n ih =>
    have h := congrArg (coeff n) hC
    simp only [coeff_bandCasimir, map_smul, smul_eq_mul] at h
    simp only [radialResponse, coeff_mk] at ih ⊢
    rw [radialCoefficient]
    apply (eq_div_iff (recurrence_denominator_ne_zero n)).mpr
    rw [ih] at h
    linear_combination -h

theorem radialResponse_first (s : ℂ) :
    coeff 1 (radialResponse s) = -casimir s / 2 := by
  norm_num [radialResponse, radialCoefficient]

theorem radialResponse_second (s : ℂ) :
    coeff 2 (radialResponse s) = casimir s * (casimir s - 3) / 12 := by
  norm_num [radialResponse, radialCoefficient]
  ring

theorem radialResponse_reciprocal (s : ℂ) :
    radialResponse (1 - s) = radialResponse s := by
  have h : casimir (1 - s) = casimir s := by dsimp [casimir]; ring
  simp only [radialResponse, h]

theorem strip_casimir_ne_zero {s : ℂ} (hs : s ∈ criticalStrip) : casimir s ≠ 0 := by
  have h0 : s ≠ 0 := by
    intro h
    subst s
    simp [criticalStrip] at hs
  have h1 : s - 1 ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    subst s
    simp [criticalStrip] at hs
  exact mul_ne_zero (mul_ne_zero (by norm_num) h0) h1

/-- The compact integral of a radial scalar is constant. Whatever that constant
is, it cannot reproduce this nonconstant response in the open arithmetic strip. -/
theorem radialResponse_ne_constant {s : ℂ} (hs : s ∈ criticalStrip) (a : ℂ) :
    radialResponse s ≠ C a := by
  intro h
  have h1 := congrArg (coeff 1) h
  rw [radialResponse_first] at h1
  simp only [coeff_succ_C] at h1
  have hz : casimir s = 0 := by
    have := (div_eq_zero_iff).mp h1
    rcases this with h | h
    · exact neg_eq_zero.mp h
    · norm_num at h
  exact strip_casimir_ne_zero hs hz

/-- The actual response germ at each arithmetic root, retaining all coefficients. -/
noncomputable def kernelRootGerm (r : ArithmeticRoot) : PowerSeries ℂ :=
  radialResponse r.val

theorem kernelRootGerm_calculation (r : ArithmeticRoot) :
    kernelRootGerm r ≠ 0 ∧
      bandCasimir (kernelRootGerm r) = casimir r.val • kernelRootGerm r ∧
      ∀ a : ℂ, kernelRootGerm r ≠ C a := by
  exact ⟨radialResponse_ne_zero r.val, radialResponse_casimir r.val,
    radialResponse_ne_constant r.property.1⟩

end CompactDualKernelRoot

#print axioms CompactDualKernelRoot.coeff_bandCasimir
#print axioms CompactDualKernelRoot.radialResponse_casimir
#print axioms CompactDualKernelRoot.radialResponse_unique
#print axioms CompactDualKernelRoot.radialResponse_reciprocal
#print axioms CompactDualKernelRoot.kernelRootGerm_calculation
