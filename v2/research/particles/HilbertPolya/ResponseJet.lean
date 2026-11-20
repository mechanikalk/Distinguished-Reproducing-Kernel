import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-!
The formal radial response and first-order scale generator.

Ported from KernelRootConstruction.lean and AlgebraicClosure.lean in the
original spectral-compatibility project. The differential expression and its
normalized formal solution are retained; no arithmetic-zero basis is imported.

These are identities in PowerSeries and its two-component response jet.
They do not assert convergence, square integrability, self-adjointness,
or the existence of a discrete spectral domain. The variable `s` is a
formal Casimir coordinate defined by `4*s*(s-1)`; no arithmetic parameter
is identified with it. See notes/existing-hamiltonian.txt.
-/

noncomputable section
namespace HilbertPolya.ResponseJet
open PowerSeries

/-- The formal coordinate for the Casimir polynomial. -/
def casimir (s : ℂ) : ℂ := 4 * s * (s - 1)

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


/-- The companion's actual differential expression, packaged as a linear map. -/
noncomputable def kernelResponseCasimir : PowerSeries ℂ →ₗ[ℂ] PowerSeries ℂ where
  toFun := bandCasimir
  map_add' f g := by
    ext n
    simp only [coeff_bandCasimir, map_add]
    ring
  map_smul' c f := by
    ext n
    simp only [coeff_bandCasimir, map_smul, smul_eq_mul, RingHom.id_apply]
    ring


abbrev KernelScaleJet := PowerSeries ℂ × PowerSeries ℂ

/-- The coefficient 1/4 and the identity term come from C = 4 D^2 - I.
No arithmetic parameter enters this generator. -/
noncomputable def kernelScaleGenerator : KernelScaleJet →ₗ[ℂ] KernelScaleJet :=
  (LinearMap.snd ℂ (PowerSeries ℂ) (PowerSeries ℂ)).prod
    ((1 / 4 : ℂ) • (kernelResponseCasimir + LinearMap.id).comp
      (LinearMap.fst ℂ (PowerSeries ℂ) (PowerSeries ℂ)))

theorem kernelScaleGenerator_apply (v : KernelScaleJet) :
    kernelScaleGenerator v = (v.2, (1 / 4 : ℂ) • (kernelResponseCasimir v.1 + v.1)) := rfl

theorem kernelScaleGenerator_square (v : KernelScaleJet) :
    (4 : ℂ) • kernelScaleGenerator (kernelScaleGenerator v) - v =
      (kernelResponseCasimir v.1, kernelResponseCasimir v.2) := by
  simp only [kernelScaleGenerator_apply, Prod.smul_mk, smul_smul]
  norm_num
  apply Prod.ext <;> simp

/-- The two scale rates are forced by the quadratic response, not selected
by the scalar radial germ, which is the same at s and 1-s. -/
theorem kernelScaleRate_iff (s a : ℂ) :
    4 * a ^ 2 - 1 = casimir s ↔ a = s - 1 / 2 ∨ a = -(s - 1 / 2) := by
  have hf : 4 * a ^ 2 - 1 - casimir s =
      4 * ((a - (s - 1 / 2)) * (a + (s - 1 / 2))) := by
    dsimp [casimir]
    ring
  rw [← sub_eq_zero, hf, mul_eq_zero]
  norm_num
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg, neg_sub]

/-- The original normalized response with the first-jet datum selecting the
s branch. Its first component remains the previously derived radial germ. -/
noncomputable def kernelScaleJet (s : ℂ) : KernelScaleJet :=
  (radialResponse s, (s - 1 / 2) • radialResponse s)

theorem kernelScaleJet_eigen (s : ℂ) :
    kernelScaleGenerator (kernelScaleJet s) = (s - 1 / 2) • kernelScaleJet s := by
  rw [kernelScaleGenerator_apply]
  apply Prod.ext
  · rfl
  · change (1 / 4 : ℂ) • (bandCasimir (radialResponse s) + radialResponse s) =
      (s - 1 / 2) • ((s - 1 / 2) • radialResponse s)
    rw [radialResponse_casimir]
    simp only [smul_add, smul_smul]
    ext n
    simp only [map_add, map_smul, smul_eq_mul, casimir]
    ring

/-- The normalized first-order equation identifies the full root response,
not merely its Casimir eigenvalue or its scalar component. -/
theorem kernelScaleJet_unique (s : ℂ) (v : KernelScaleJet)
    (h0 : PowerSeries.coeff 0 v.1 = 1)
    (hD : kernelScaleGenerator v = (s - 1 / 2) • v) :
    v = kernelScaleJet s := by
  have hg := congrArg Prod.fst hD
  change v.2 = (s - 1 / 2) • v.1 at hg
  have hh := congrArg Prod.snd hD
  change (1 / 4 : ℂ) • (kernelResponseCasimir v.1 + v.1) =
    (s - 1 / 2) • v.2 at hh
  rw [hg, smul_smul] at hh
  have hC : kernelResponseCasimir v.1 = casimir s • v.1 := by
    ext n
    have hn := congrArg (PowerSeries.coeff n) hh
    simp only [map_smul, map_add, smul_eq_mul] at hn ⊢
    dsimp [casimir]
    linear_combination 4 * hn
  have hf : v.1 = radialResponse s := radialResponse_unique s v.1 h0 hC
  apply Prod.ext
  · exact hf
  · change v.2 = (s - 1 / 2) • radialResponse s
    rw [hg, hf]

/-- Every successive scale response is generated by the same operator. -/
theorem kernelScaleJet_recursive_response (s : ℂ) (n : ℕ) :
    (kernelScaleGenerator : KernelScaleJet → KernelScaleJet)^[n] (kernelScaleJet s) =
      (s - 1 / 2) ^ n • kernelScaleJet s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, kernelScaleJet_eigen,
      smul_smul, pow_succ]

/-- Keeping the first derivative distinguishes the reciprocal labels that
the scalar radial response alone identifies. -/
theorem kernelScaleJet_eq_iff (s q : ℂ) : kernelScaleJet s = kernelScaleJet q ↔ s = q := by
  constructor
  · intro h
    have h0 := congrArg (fun v : KernelScaleJet => PowerSeries.coeff 0 v.2) h
    simpa [kernelScaleJet, radialResponse_normalized] using h0
  · rintro rfl
    rfl


end HilbertPolya.ResponseJet
