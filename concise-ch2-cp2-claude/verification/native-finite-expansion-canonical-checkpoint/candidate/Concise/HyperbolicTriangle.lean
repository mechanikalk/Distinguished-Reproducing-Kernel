import Concise.HyperbolicPositiveCone
import Concise.HyperbolicArcosh

/-! Scratch construction on the positive rays of diag(1,-1,-1).
No metric readout law, global projective metric, or Riemannian identification is assumed. -/
noncomputable section
namespace Concise.HyperbolicTriangle
open HermitianCycles QuadranceSpread HyperbolicPositiveCone

@[simp] theorem energy_zero : energy (0 : Homogeneous) = 0 := by simp [energy, tailEnergy]

theorem positive_nonzero (x : Homogeneous) (hx : Positive x) : x ≠ 0 := by
  intro h
  simp [h, Positive] at hx

theorem energy_smul (a : ℂ) (x : Homogeneous) : energy (a • x) = Complex.normSq a * energy x := by
  simp only [energy, tailEnergy, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]
  ring

theorem positive_smul (a : ℂ) (ha : a ≠ 0) (x : Homogeneous) (hx : Positive x) :
    Positive (a • x) := by
  change 0 < energy (a • x)
  rw [energy_smul]
  exact mul_pos (Complex.normSq_pos.mpr ha) hx

theorem projected_energy_nonnull (x y : Homogeneous) (hy : energy y ≠ 0) :
    energy (projected false x y) =
      energy x - Complex.normSq (signedHermitian false x y) / energy y := by
  have h := QuadranceSpread.projected_norm false x y (by
    rw [HyperbolicPositiveCone.diagonal_eq_energy]
    exact Complex.ofReal_ne_zero.mpr hy)
  rw [HyperbolicPositiveCone.diagonal_eq_energy, HyperbolicPositiveCone.diagonal_eq_energy,
    HyperbolicPositiveCone.diagonal_eq_energy] at h
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_sub, Complex.ofReal_div] using h)

theorem projected_orthogonal (x v y : Homogeneous)
    (hxy : signedHermitian false x y = 0) (hvy : signedHermitian false v y = 0) :
    signedHermitian false (projected false x v) y = 0 := by
  rw [projected, pairing_sub_left, pairing_smul_left, hxy, hvy, mul_zero, sub_zero]

/-- Cauchy–Schwarz for the negative orthogonal complement, derived by a second
literal signed projection, including zero residual vectors. -/
theorem orthogonal_cauchy (u v y : Homogeneous) (hy : Positive y)
    (huy : signedHermitian false u y = 0) (hvy : signedHermitian false v y = 0) :
    Complex.normSq (signedHermitian false u v) ≤ energy u * energy v := by
  by_cases hv : v = 0
  · simp [hv, signedHermitian]
  · have hvn := orthogonal_energy_neg v y hy hvy hv
    have hn := orthogonal_energy_nonpos (projected false u v) y hy
      (projected_orthogonal u v y huy hvy)
    rw [projected_energy_nonnull u v (ne_of_lt hvn)] at hn
    exact (le_div_iff_of_neg hvn).mp (by linarith)

/-- Actual mixed projection decomposition for a unit positive middle vector. -/
theorem unit_mixed_projection (x y z : Homogeneous) (hy : energy y = 1) :
    signedHermitian false (projected false x y) (projected false z y) =
      signedHermitian false x z - signedHermitian false x y * signedHermitian false y z := by
  have hyy : signedHermitian false y y = 1 := by rw [HyperbolicPositiveCone.diagonal_eq_energy, hy]; rfl
  simp only [projected, pairing_sub_left, pairing_sub_right, pairing_smul_left,
    pairing_smul_right, hyy, div_one, mul_one]
  ring

theorem norm_pair_comm (x y : Homogeneous) :
    ‖signedHermitian false x y‖ = ‖signedHermitian false y x‖ := by
  rw [signedHermitian_swap false x y]
  simp

theorem unit_pair_ge_one (x y : Homogeneous) (hx : energy x = 1) (hy : energy y = 1) :
    1 ≤ ‖signedHermitian false x y‖ := by
  have hp : Positive y := by change 0 < energy y; rw [hy]; norm_num
  have hc := reverse_cauchy x y hp
  rw [hx, hy, one_mul, Complex.normSq_eq_norm_sq] at hc
  nlinarith [norm_nonneg (signedHermitian false x y)]

/-- The required three-vector bound is proved from the actual negative
orthogonal complement and complex norm triangle inequality. -/
theorem unit_overlap_bound (x y z : Homogeneous)
    (hx : energy x = 1) (hy : energy y = 1) (hz : energy z = 1) :
    ‖signedHermitian false x z‖ ≤
      ‖signedHermitian false x y‖ * ‖signedHermitian false y z‖ +
        Real.sqrt (‖signedHermitian false x y‖ ^ 2 - 1) *
          Real.sqrt (‖signedHermitian false y z‖ ^ 2 - 1) := by
  have hyp : Positive y := by change 0 < energy y; rw [hy]; norm_num
  have hup := projection_incident false x y (positive_diagonal_ne_zero y hyp)
  have hvp := projection_incident false z y (positive_diagonal_ne_zero y hyp)
  have hu : energy (projected false x y) = 1 - ‖signedHermitian false x y‖ ^ 2 := by
    rw [projected_energy x y hyp, hx, hy, div_one, Complex.normSq_eq_norm_sq]
  have hv : energy (projected false z y) = 1 - ‖signedHermitian false y z‖ ^ 2 := by
    rw [projected_energy z y hyp, hz, hy, div_one, Complex.normSq_eq_norm_sq, norm_pair_comm z y]
  have hc := orthogonal_cauchy (projected false x y) (projected false z y) y hyp hup hvp
  rw [hu, hv, Complex.normSq_eq_norm_sq] at hc
  have ha := unit_pair_ge_one x y hx hy
  have hb := unit_pair_ge_one y z hy hz
  have han : 0 ≤ ‖signedHermitian false x y‖ ^ 2 - 1 := by nlinarith
  have hbn : 0 ≤ ‖signedHermitian false y z‖ ^ 2 - 1 := by nlinarith
  have hs := Real.sq_sqrt han
  have ht := Real.sq_sqrt hbn
  have hsq : ‖signedHermitian false (projected false x y) (projected false z y)‖ ^ 2 ≤
      (Real.sqrt (‖signedHermitian false x y‖ ^ 2 - 1) *
        Real.sqrt (‖signedHermitian false y z‖ ^ 2 - 1)) ^ 2 := by
    rw [mul_pow, hs, ht]
    nlinarith [hc]
  have hres : ‖signedHermitian false (projected false x y) (projected false z y)‖ ≤
      Real.sqrt (‖signedHermitian false x y‖ ^ 2 - 1) *
        Real.sqrt (‖signedHermitian false y z‖ ^ 2 - 1) := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (‖signedHermitian false x y‖ ^ 2 - 1))
      (Real.sqrt_nonneg (‖signedHermitian false y z‖ ^ 2 - 1))]
  have he : signedHermitian false x z =
      signedHermitian false x y * signedHermitian false y z +
        signedHermitian false (projected false x y) (projected false z y) := by
    rw [unit_mixed_projection x y z hy]
    ring
  calc
    ‖signedHermitian false x z‖ = ‖signedHermitian false x y * signedHermitian false y z +
      signedHermitian false (projected false x y) (projected false z y)‖ := congrArg norm he
    _ ≤ ‖signedHermitian false x y * signedHermitian false y z‖ +
      ‖signedHermitian false (projected false x y) (projected false z y)‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_mul]; linarith

theorem realPair_rescaling (x y : Homogeneous) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    realPair (a • x) (b • y) = realPair x y := by
  have hn : Complex.normSq (signedHermitian false (a • x) (b • y)) =
      (Complex.normSq a * Complex.normSq b) * Complex.normSq (signedHermitian false x y) := by
    rw [signedHermitian_smul]
    simp only [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
  rw [realPair, realPair, hn, energy_smul, energy_smul,
    show (Complex.normSq a * energy x) * (Complex.normSq b * energy y) =
      (Complex.normSq a * Complex.normSq b) * (energy x * energy y) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero (ne_of_gt (Complex.normSq_pos.mpr ha))
    (ne_of_gt (Complex.normSq_pos.mpr hb)))

def normalize (x : Homogeneous) : Homogeneous := ((Real.sqrt (energy x) : ℂ)⁻¹) • x

theorem normalize_energy (x : Homogeneous) (hx : Positive x) : energy (normalize x) = 1 := by
  rw [normalize, energy_smul, Complex.normSq_inv, Complex.normSq_ofReal,
    Real.mul_self_sqrt hx.le, inv_mul_cancel₀ (ne_of_gt hx)]

theorem normalize_scale_ne_zero (x : Homogeneous) (hx : Positive x) :
    (Real.sqrt (energy x) : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hx)))

def pairArg (x y : Homogeneous) : ℝ := Real.sqrt (realPair x y)

theorem unit_pairArg (x y : Homogeneous) (hx : energy x = 1) (hy : energy y = 1) :
    pairArg x y = ‖signedHermitian false x y‖ := by
  rw [pairArg, realPair, hx, hy, one_mul, div_one, Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

theorem normalize_pairArg (x y : Homogeneous) (hx : Positive x) (hy : Positive y) :
    pairArg (normalize x) (normalize y) = pairArg x y := by
  unfold pairArg normalize
  rw [realPair_rescaling x y _ _ (normalize_scale_ne_zero x hx) (normalize_scale_ne_zero y hy)]

theorem pairArg_ge_one (x y : Homogeneous) (hx : Positive x) (hy : Positive y) :
    1 ≤ pairArg x y := by
  have h := realPair_ge_one x y hx hy
  change 1 ≤ Real.sqrt (realPair x y)
  simpa using Real.sqrt_le_sqrt h

def vectorDistance (x y : Homogeneous) : ℝ := 2 * Real.arcosh (pairArg x y)

theorem vectorDistance_triangle (x y z : Homogeneous)
    (hx : Positive x) (hy : Positive y) (hz : Positive z) :
    vectorDistance x z ≤ vectorDistance x y + vectorDistance y z := by
  have hx' := normalize_energy x hx
  have hy' := normalize_energy y hy
  have hz' := normalize_energy z hz
  have he (a b : Homogeneous) (ha : Positive a) (hb : Positive b) :
      ‖signedHermitian false (normalize a) (normalize b)‖ = pairArg a b :=
    (unit_pairArg _ _ (normalize_energy a ha) (normalize_energy b hb)).symm.trans
      (normalize_pairArg a b ha hb)
  have ht := HyperbolicArcosh.two_arcosh_triangle_of_overlap_bound
    ‖signedHermitian false (normalize x) (normalize y)‖
    ‖signedHermitian false (normalize y) (normalize z)‖
    ‖signedHermitian false (normalize x) (normalize z)‖
    (unit_pair_ge_one _ _ hx' hy') (unit_pair_ge_one _ _ hy' hz')
    (unit_pair_ge_one _ _ hx' hz') (unit_overlap_bound _ _ _ hx' hy' hz')
  simpa only [he x y hx hy, he y z hy hz, he x z hx hz, vectorDistance] using ht

end Concise.HyperbolicTriangle
