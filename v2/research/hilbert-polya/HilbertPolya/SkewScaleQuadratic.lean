import HilbertPolya.CasimirFrameBalance
import HilbertPolya.CriticalLineEnergyNecessity

/-!
Finite skew-adjoint scale-generator Casimir identities.

For a positive-definite matrix metric and an explicitly skew-adjoint scale
matrix D, the Casimir 4 D² - I has quadratic form -4 ‖Dv‖² - ‖v‖².
Weak matching on a nonstationary vector consequently selects a real Casimir
below -1, and the parameterization 4s(s-1) gives the nonreal critical line.

The positive metric, skew-adjointness, and weak matching are explicit inputs.
This module does not identify an infinite-dimensional boost domain, an
arithmetic zero, or a formal response with a vector in that positive carrier.
-/

noncomputable section
namespace HilbertPolya.SkewScaleQuadratic

open Matrix
open HilbertPolya.ResponseJet
open HilbertPolya.CriticalLineEnergyNecessity
open HilbertPolya.CasimirFrameBalance
open HilbertPolya.AntipodalMetricTransfer
open HilbertPolya.ConjugateAntipodalTransfer
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Hermitian quadratic pairing `vᴴ * G * w` for a matrix `G`. -/
def metricPairing (G : Matrix n n ℂ) (v w : n → ℂ) : ℂ :=
  star v ⬝ᵥ G.mulVec w

/-- The Casimir matrix `4 D^2 - 1` associated to a first-order scale generator `D`. -/
def scaleCasimir (D : Matrix n n ℂ) : Matrix n n ℂ :=
  (4 : ℂ) • (D * D) - 1

/-- Weak scalar Casimir residual `vᴴ G (4 D^2 - 1) v - μ (vᴴ G v)`. -/
def skewWeakResidual (G D : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ) : ℂ :=
  metricPairing G v ((scaleCasimir D).mulVec v) - μ * metricPairing G v v

omit [DecidableEq n] in
theorem metricPairing_self_real_pos (G : Matrix n n ℂ) (hG : G.PosDef)
    (v : n → ℂ) (hv : v ≠ 0) :
    (metricPairing G v v).im = 0 ∧ 0 < (metricPairing G v v).re := by
  have hpos : 0 < star v ⬝ᵥ G.mulVec v := hG.dotProduct_mulVec_pos hv
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hpos
  exact ⟨him.symm, hre⟩

omit [DecidableEq n] in
theorem metricPairing_self_eq_re (G : Matrix n n ℂ) (hG : G.PosDef)
    (v : n → ℂ) :
    metricPairing G v v = ((metricPairing G v v).re : ℂ) := by
  by_cases hv : v = 0
  · subst v
    simp [metricPairing]
  · obtain ⟨him, _⟩ := metricPairing_self_real_pos G hG v hv
    apply Complex.ext <;> simp [him]

/-- If `D` is `G`-skew-adjoint (`Dᴴ * G = -G * D`), then the quadratic form of
`scaleCasimir D = 4 D^2 - 1` is `-4 * ‖D v‖_G^2 - ‖v‖_G^2`. -/
theorem skew_casimir_quadratic_identity (G D : Matrix n n ℂ)
    (hskew : D.conjTranspose * G = -(G * D)) (v : n → ℂ) :
    metricPairing G v ((scaleCasimir D).mulVec v) =
      -(4 : ℂ) * metricPairing G (D.mulVec v) (D.mulVec v) -
        metricPairing G v v := by
  have htransfer : metricPairing G (D.mulVec v) (D.mulVec v) =
      -metricPairing G v (D.mulVec (D.mulVec v)) := by
    unfold metricPairing
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hskew,
      Matrix.neg_mulVec, dotProduct_neg, ← mulVec_mulVec]
  have hscale : metricPairing G v ((scaleCasimir D).mulVec v) =
      4 * metricPairing G v (D.mulVec (D.mulVec v)) - metricPairing G v v := by
    simp only [metricPairing, scaleCasimir, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hscale, htransfer]
  ring

/-- Imaginary and real parts of `skewWeakResidual` for a `G`-skew-adjoint `D`. -/
theorem skewWeakResidual_re_im (G D : Matrix n n ℂ) (hG : G.PosDef)
    (hskew : D.conjTranspose * G = -(G * D)) (μ : ℂ) (v : n → ℂ) :
    (skewWeakResidual G D μ v).re =
      -4 * (metricPairing G (D.mulVec v) (D.mulVec v)).re -
        (1 + μ.re) * (metricPairing G v v).re ∧
    (skewWeakResidual G D μ v).im =
      -μ.im * (metricPairing G v v).re := by
  unfold skewWeakResidual
  rw [skew_casimir_quadratic_identity G D hskew v,
    metricPairing_self_eq_re G hG (D.mulVec v),
    metricPairing_self_eq_re G hG v]
  constructor
  · simp [Complex.mul_re]
    ring
  · simp [Complex.mul_im]

/-- Weak Casimir matching on any non-stationary vector (`D.mulVec v ≠ 0`) of a
`G`-skew-adjoint scale generator forces `μ.im = 0 ∧ μ.re < -1`. -/
theorem casimir_region_of_skew_weak_match (G D : Matrix n n ℂ) (hG : G.PosDef)
    (hskew : D.conjTranspose * G = -(G * D)) (μ : ℂ) (v : n → ℂ)
    (hDv : D.mulVec v ≠ 0)
    (hmatch : skewWeakResidual G D μ v = 0) :
    μ.im = 0 ∧ μ.re < -1 := by
  have hv : v ≠ 0 := by
    intro h0
    apply hDv
    simp [h0]
  have hpos_v : 0 < (metricPairing G v v).re :=
    (metricPairing_self_real_pos G hG v hv).2
  have hpos_Dv : 0 < (metricPairing G (D.mulVec v) (D.mulVec v)).re :=
    (metricPairing_self_real_pos G hG (D.mulVec v) hDv).2
  obtain ⟨hre, him⟩ := skewWeakResidual_re_im G D hG hskew μ v
  have hre0 : (skewWeakResidual G D μ v).re = 0 := by rw [hmatch]; rfl
  have him0 : (skewWeakResidual G D μ v).im = 0 := by rw [hmatch]; rfl
  rw [hre] at hre0
  rw [him] at him0
  have hmu_im : μ.im = 0 := by
    have hz : μ.im * (metricPairing G v v).re = 0 := by linarith
    exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt hpos_v)
  have hmu_re : μ.re < -1 := by
    have hprod : (1 + μ.re) * (metricPairing G v v).re < 0 := by linarith
    nlinarith
  exact ⟨hmu_im, hmu_re⟩

/-- Critical-line and frame-balance consequences of positive skew weak matching:
Whenever `casimir s` weakly matches a non-stationary mode (`D.mulVec v ≠ 0`) of
a `G`-skew-adjoint scale generator `D` (`Dᴴ G = -G D`, `G.PosDef`), then:
1. `AdmitsPositiveEnergy (casimir s)` follows from these hypotheses.
2. `s.re = 1 / 2` and `s.im ≠ 0`.
3. The native four-marker pullback Gram matrix is channel-balanced (`K(s) 2 2 = K(s) 0 0`).
4. `parameterFrame s` satisfies same-parameter conjugate-antipodal symmetry
   (`S * conjMatrix (parameterFrame s) = parameterFrame s * S`). -/
theorem critical_line_and_frame_balance_of_skew_weak_match
    (compact : Bool) (G D : Matrix n n ℂ) (hG : G.PosDef)
    (hskew : D.conjTranspose * G = -(G * D)) (s : ℂ) (v : n → ℂ)
    (hDv : D.mulVec v ≠ 0)
    (hmatch : skewWeakResidual G D (casimir s) v = 0) :
    AdmitsPositiveEnergy (casimir s) ∧
      s.re = 1 / 2 ∧ s.im ≠ 0 ∧
      nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0 ∧
      parameterFrame (partnerParam s) = parameterFrame s ∧
      antipodalSwap * conjMatrix (parameterFrame s) =
        parameterFrame s * antipodalSwap := by
  have hreg := casimir_region_of_skew_weak_match G D hG hskew (casimir s) v hDv hmatch
  have hpos : AdmitsPositiveEnergy (casimir s) :=
    (positive_energy_iff_casimir_region (casimir s)).mpr hreg
  obtain ⟨hsre, hsim⟩ := (positive_energy_iff_critical_line s).mp hpos
  have hbal : nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0 :=
    (nativePullbackGram_balanced_iff_critical_line compact s).mpr hsre
  have hconj : antipodalSwap * conjMatrix (parameterFrame s) =
      parameterFrame s * antipodalSwap :=
    (parameterFrame_conjugate_iff s).mpr hsre
  exact ⟨hpos, hsre, hsim, hbal, (partnerFrame_eq_self_iff s).mpr hsre, hconj⟩

/-- An actual matrix eigenvector satisfies the scalar weak-matching equation. -/
theorem weak_match_of_eigenvector (G D : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ)
    (heigen : (scaleCasimir D).mulVec v = μ • v) :
    skewWeakResidual G D μ v = 0 := by
  unfold skewWeakResidual
  rw [heigen]
  simp only [metricPairing, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    sub_self]

/-- The stationary sector has the exact threshold Casimir -1. -/
theorem skewWeakResidual_stationary (G D : Matrix n n ℂ)
    (hskew : D.conjTranspose * G = -(G * D)) (μ : ℂ) (v : n → ℂ)
    (hDv : D.mulVec v = 0) :
    skewWeakResidual G D μ v = -(1 + μ) * metricPairing G v v := by
  unfold skewWeakResidual
  rw [skew_casimir_quadratic_identity G D hskew v, hDv]
  have hz : metricPairing G (0 : n → ℂ) 0 = 0 := by simp [metricPairing]
  rw [hz]
  ring

theorem stationary_weak_match_iff (G D : Matrix n n ℂ) (hG : G.PosDef)
    (hskew : D.conjTranspose * G = -(G * D)) (μ : ℂ) (v : n → ℂ)
    (hv : v ≠ 0) (hDv : D.mulVec v = 0) :
    skewWeakResidual G D μ v = 0 ↔ μ = -1 := by
  have hnorm : metricPairing G v v ≠ 0 := by
    intro hz
    have hp := (metricPairing_self_real_pos G hG v hv).2
    rw [hz] at hp
    exact (lt_irrefl 0) hp
  rw [skewWeakResidual_stationary G D hskew μ v hDv, mul_eq_zero,
    or_iff_left hnorm, neg_eq_zero]
  constructor <;> intro h <;> linear_combination h

/-- The complete weak-matching region includes the stationary threshold. -/
theorem casimir_closed_region_of_skew_weak_match (G D : Matrix n n ℂ)
    (hG : G.PosDef) (hskew : D.conjTranspose * G = -(G * D))
    (μ : ℂ) (v : n → ℂ) (hv : v ≠ 0)
    (hmatch : skewWeakResidual G D μ v = 0) :
    μ.im = 0 ∧ μ.re ≤ -1 := by
  by_cases hDv : D.mulVec v = 0
  · have hm := (stationary_weak_match_iff G D hG hskew μ v hv hDv).mp hmatch
    simp [hm]
  · obtain ⟨hi, hr⟩ := casimir_region_of_skew_weak_match G D hG hskew μ v hDv hmatch
    exact ⟨hi, le_of_lt hr⟩

/-- Equality in the upper Casimir bound detects stationarity on matched vectors. -/
theorem weak_match_threshold_iff_stationary (G D : Matrix n n ℂ)
    (hG : G.PosDef) (hskew : D.conjTranspose * G = -(G * D))
    (μ : ℂ) (v : n → ℂ) (hv : v ≠ 0)
    (hmatch : skewWeakResidual G D μ v = 0) :
    μ = -1 ↔ D.mulVec v = 0 := by
  constructor
  · intro hm
    by_contra hDv
    have hr := (casimir_region_of_skew_weak_match G D hG hskew μ v hDv hmatch).2
    rw [hm] at hr
    norm_num at hr
  · intro hDv
    exact (stationary_weak_match_iff G D hG hskew μ v hv hDv).mp hmatch

end HilbertPolya.SkewScaleQuadratic
