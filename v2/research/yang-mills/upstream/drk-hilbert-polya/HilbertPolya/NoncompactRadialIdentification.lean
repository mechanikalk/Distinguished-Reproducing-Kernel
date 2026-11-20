import HilbertPolya.NoncompactBoundaryZeros
import HilbertPolya.ResponseJet

/-!
Exact formal identification of the noncompact radial differential expression
with the projector coefficient recurrence. The normalized degree-d projector
symbol is `((d+1)*(d+2)/2) * X^d * (1-X)^3`.

The CH² radial operator is
`X*(1-X)^2*f'' + (1-X)*(2-X)*f'`.
Conjugating by `(1-X)^3` gives the coefficients `2-7*X` and `9*X-6`.
All statements below are formal power-series identities. They do not require
convergence, supply an infinite operator domain, or identify arithmetic zeros.
-/

noncomputable section
namespace HilbertPolya.NoncompactRadialIdentification

open PowerSeries
open HilbertPolya.ResponseJet
open HilbertPolya.NoncompactProjectorQuadratic

/-- Kernel coefficient in the degree-d noncompact coherent projector symbol.
The degree-d section-space rank is `d+1`, a different weight. -/
def projectorWeight (d : ℕ) : ℂ := ((d : ℂ)+1)*(d+2)/2

theorem projectorWeight_eq_choose (d : ℕ) :
    projectorWeight d = ((d+2).choose 2 : ℂ) := by
  rw [Nat.cast_choose_two]
  simp only [projectorWeight, Nat.cast_add, Nat.cast_ofNat]
  ring

def weightedSeries (v : ℕ → ℂ) : PowerSeries ℂ :=
  mk fun d => projectorWeight d * v d

def normalization : PowerSeries ℂ := (1-X)^3

/-- The formal normalized projector symbol of a coefficient sequence. -/
def projectorSymbol (v : ℕ → ℂ) : PowerSeries ℂ :=
  normalization * weightedSeries v

/-- The radial expression calculated from the noncompact metric. -/
def radialCasimir (f : PowerSeries ℂ) : PowerSeries ℂ :=
  X*(1-X)^2*derivative ℂ (derivative ℂ f) +
    (1-X)*(2-X)*derivative ℂ f

/-- The conjugated radial expression, arranged for coefficient evaluation. -/
def projectorCasimir (f : PowerSeries ℂ) : PowerSeries ℂ :=
  derivative ℂ (eulerDerivative f) + derivative ℂ f -
    (2 : ℂ) • eulerDerivative (eulerDerivative f) -
    (7 : ℂ) • eulerDerivative f - (6 : ℂ) • f +
    X * (eulerDerivative (eulerDerivative f) +
      (6 : ℂ) • eulerDerivative f + (9 : ℂ) • f)

theorem projectorWeight_ne_zero (d : ℕ) : projectorWeight d ≠ 0 := by
  have h1 : (d : ℂ)+1 ≠ 0 := by exact_mod_cast (show d+1 ≠ 0 by omega)
  have h2 : (d : ℂ)+2 ≠ 0 := by exact_mod_cast (show d+2 ≠ 0 by omega)
  exact div_ne_zero (mul_ne_zero h1 h2) (by norm_num)

theorem weightedSeries_injective : Function.Injective weightedSeries := by
  intro v w h
  funext d
  have hc := congrArg (coeff d) h
  simp only [weightedSeries, coeff_mk] at hc
  exact mul_left_cancel₀ (projectorWeight_ne_zero d) hc

theorem projectorCasimir_differential (f : PowerSeries ℂ) :
    projectorCasimir f = X*(1-X)^2*derivative ℂ (derivative ℂ f) +
      (1-X)*(2-7*X)*derivative ℂ f + (9*X-6)*f := by
  simp only [projectorCasimir, eulerDerivative, Derivation.leibniz,
    derivative_X, smul_eq_mul, mul_one, smul_eq_C_mul, map_ofNat]
  ring

/-- Exact differentiation of the cubic normalization. -/
theorem radialCasimir_normalization (f : PowerSeries ℂ) :
    radialCasimir (normalization*f) = normalization*projectorCasimir f := by
  rw [projectorCasimir_differential]
  have h3 : derivative ℂ (3 : PowerSeries ℂ) = 0 :=
    (derivative ℂ).map_natCast 3
  simp [radialCasimir, normalization, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, map_sub, h3]
  ring

theorem coeff_projectorCasimir_zero (f : PowerSeries ℂ) :
    coeff 0 (projectorCasimir f) = 2*coeff 1 f - 6*coeff 0 f := by
  simp only [projectorCasimir, map_add, map_sub, map_smul, coeff_eulerDerivative,
    coeff_derivative, coeff_zero_X_mul, smul_eq_mul, Nat.cast_zero, Nat.zero_add,
    Nat.cast_one]
  ring

theorem coeff_projectorCasimir_succ (f : PowerSeries ℂ) (d : ℕ) :
    coeff (d+1) (projectorCasimir f) =
      ((d : ℂ)+2)*(d+3)*coeff (d+2) f -
      (2*d+5)*(d+3)*coeff (d+1) f + (d+3)^2*coeff d f := by
  simp only [projectorCasimir, map_add, map_sub, map_smul, coeff_eulerDerivative,
    coeff_derivative, coeff_succ_X_mul, smul_eq_mul, Nat.cast_add, Nat.cast_one,
    ]
  ring

/-- The recurrence is exactly the coefficient action after the projector weights. -/
theorem weightedSeries_intertwining (v : ℕ → ℂ) :
    projectorCasimir (weightedSeries v) = weightedSeries (coefficient v) := by
  ext d
  cases d with
  | zero =>
      simp [coeff_projectorCasimir_zero, weightedSeries, projectorWeight, coefficient]
      ring
  | succ d =>
      simp only [coeff_projectorCasimir_succ, weightedSeries, coeff_mk,
        projectorWeight, coefficient, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat]
      ring

/-- Native radial differentiation and the three-term coefficient operator commute. -/
theorem projectorSymbol_intertwining (v : ℕ → ℂ) :
    radialCasimir (projectorSymbol v) = projectorSymbol (coefficient v) := by
  rw [projectorSymbol, radialCasimir_normalization, weightedSeries_intertwining]
  rfl

theorem coeff_projectorSymbol_zero (v : ℕ → ℂ) :
    coeff 0 (projectorSymbol v) = v 0 := by
  simp [projectorSymbol, normalization, weightedSeries, projectorWeight]

theorem normalization_ne_zero : normalization ≠ 0 := by
  intro h
  have h0 := congrArg (coeff 0) h
  simp [normalization] at h0

theorem projectorSymbol_injective : Function.Injective projectorSymbol := by
  intro v w h
  apply weightedSeries_injective
  exact mul_left_cancel₀ normalization_ne_zero h

theorem projectorSymbol_smul (μ : ℂ) (v : ℕ → ℂ) :
    projectorSymbol (fun d => μ*v d) = μ • projectorSymbol v := by
  unfold projectorSymbol
  rw [← mul_smul_comm]
  congr 1
  ext d
  simp only [weightedSeries, coeff_mk, map_smul, smul_eq_mul]
  ring

/-- Formal radial eigenmodes are precisely the recurrence eigenmodes. -/
theorem projectorSymbol_eigen_iff (μ : ℂ) (v : ℕ → ℂ) :
    radialCasimir (projectorSymbol v) = μ • projectorSymbol v ↔
      ∀ d, coefficient v d = μ*v d := by
  rw [projectorSymbol_intertwining, ← projectorSymbol_smul]
  constructor
  · intro h
    exact congrFun (projectorSymbol_injective h)
  · intro h
    exact congrArg projectorSymbol (funext h)

/-- Canonical normalized noncompact symbol obtained from the recurrence. -/
def normalizedResponse (μ : ℂ) : PowerSeries ℂ :=
  projectorSymbol (NoncompactBoundaryZeros.projectorResponse μ)

theorem normalizedResponse_casimir (μ : ℂ) :
    radialCasimir (normalizedResponse μ) = μ • normalizedResponse μ := by
  apply (projectorSymbol_eigen_iff μ _).mpr
  exact NoncompactBoundaryZeros.projectorResponse_recurrence μ

theorem normalizedResponse_zero (μ : ℂ) :
    coeff 0 (normalizedResponse μ) = 1 := by
  rw [normalizedResponse, coeff_projectorSymbol_zero]
  rfl

theorem normalizedResponse_ne_zero (μ : ℂ) : normalizedResponse μ ≠ 0 := by
  intro h
  have h0 := congrArg (coeff 0) h
  rw [normalizedResponse_zero, map_zero] at h0
  exact one_ne_zero h0

end HilbertPolya.NoncompactRadialIdentification
