import Drk.Papers.NoFreeParameters.KernelJetCarrier
import Drk.Papers.NoFreeParameters.IntrinsicGeneratorRecovery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Calculate first and mixed responses of the explicit signed chart kernels.
The mixed response has a common scalar pairing term and one term formed from
the same evaluation pair. Its coefficients are computed from the kernel.
Its skew part is connected to the full intrinsic commutator with the central
remainder retained. Exact kernel symmetry also supplies transport of this
differential. It is not asserted to be the finite DRK whole-state return.
-/

noncomputable section
namespace Drk.FPL.KernelMixedResponse

open KernelJetCarrier

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ

local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

variable {n : Type*} [Fintype n]

/-- Calculated first response in the second kernel argument. -/
def firstResponse (compact : Bool) (p : ℕ) (z w v : n → ℂ) : ℂ :=
  if compact then
    (p : ℂ) * (1 + overlap z w) ^ (p - 1) * overlap z v
  else
    (p : ℂ) * overlap z v / (1 - overlap z w) ^ (p + 1)

/-- Differentiate the actual kernel at an arbitrary valid label, without
assuming that the label or evaluation point is the origin. -/
-- Review role: BRIDGE | KernelMixedResponse.kernel_label_derivative
theorem kernel_label_derivative (compact : Bool) (m : ℕ) (z w v : n → ℂ)
    (hchart : compact = false → 1 - overlap z w ≠ 0) :
    HasDerivAt (fun t : ℝ => kernel compact (m + 2) z (w + t • v))
      (firstResponse compact (m + 2) z w v) 0 := by
  let q := overlap z w
  let r := overlap z v
  have ht : HasDerivAt (fun t : ℂ => q + t * r) r 0 := by
    simpa only [one_mul] using ((hasDerivAt_id (0 : ℂ)).mul_const r).const_add q
  cases compact
  · have hb : 1 - q ≠ 0 := hchart rfl
    have h := ((((hasDerivAt_const (0 : ℂ) 1).sub ht).pow (m + 2)).inv
      (by simpa using pow_ne_zero (m + 2) hb)).comp_ofReal (z := (0 : ℝ))
    convert h using 1
    · ext t
      simp [kernel, q, r, overlap_add_right, overlap_real_smul_right]
    · dsimp [firstResponse, q, r] at *
      simp only [zero_mul, add_zero, zero_sub]
      field_simp [hb]
      simp only [pow_add]
      ring
  · have h := (((hasDerivAt_const (0 : ℂ) 1).add ht).pow (m + 2)).comp_ofReal
      (z := (0 : ℝ))
    convert h using 1
    · ext t
      simp [kernel, q, r, overlap_add_right, overlap_real_smul_right]
    · simp [firstResponse, q, r]

/-- The mixed response splits into the scalar identity pairing and one dyad
from the same evaluation pair, in arbitrary finite complex dimension. -/
-- Review role: BRIDGE | KernelMixedResponse.kernel_mixed_derivative
theorem kernel_mixed_derivative (compact : Bool) (m : ℕ) (z w u v : n → ℂ)
    (hchart : compact = false → 1 - overlap z w ≠ 0) :
    HasDerivAt (fun t : ℝ => firstResponse compact (m + 2) (z + t • u) w v)
      (if compact then
        ((m + 2 : ℕ) : ℂ) * (1 + overlap z w) ^ (m + 1) * overlap u v +
          ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) *
            (1 + overlap z w) ^ m * overlap u w * overlap z v
      else
        ((m + 2 : ℕ) : ℂ) * overlap u v / (1 - overlap z w) ^ (m + 3) +
          ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
            overlap u w * overlap z v / (1 - overlap z w) ^ (m + 4)) 0 := by
  let q := overlap z w
  let r := overlap u w
  let a := overlap z v
  let b := overlap u v
  have hq : HasDerivAt (fun t : ℂ => q + t * r) r 0 := by
    simpa only [one_mul] using ((hasDerivAt_id (0 : ℂ)).mul_const r).const_add q
  have ha : HasDerivAt (fun t : ℂ => a + t * b) b 0 := by
    simpa only [one_mul] using ((hasDerivAt_id (0 : ℂ)).mul_const b).const_add a
  have hov (x : n → ℂ) (t : ℝ) :
      overlap (z + t • u) x = overlap z x + (t : ℂ) * overlap u x := by
    simp [overlap, Complex.real_smul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  cases compact
  · have hb : 1 - q ≠ 0 := hchart rfl
    have h := ((ha.const_mul ((m + 2 : ℕ) : ℂ)).div
      (((hasDerivAt_const (0 : ℂ) 1).sub hq).pow (m + 3))
      (by simpa using pow_ne_zero (m + 3) hb)).comp_ofReal (z := (0 : ℝ))
    convert h using 1
    · ext t
      simp [firstResponse, hov, q, r, a, b, Nat.add_assoc]
    · dsimp [q, r, a, b] at *
      simp only [zero_mul, add_zero, zero_sub]
      field_simp [hb]
      simp only [pow_add]
      push_cast
      ring
  · have h := (((((hasDerivAt_const (0 : ℂ) 1).add hq).pow (m + 1)).const_mul
      ((m + 2 : ℕ) : ℂ)).mul ha).comp_ofReal (z := (0 : ℝ))
    convert h using 1
    · ext t
      simp [firstResponse, hov, q, r, a, b]
    · dsimp [q, r, a, b]
      simp only [Nat.cast_add, Nat.cast_ofNat]
      ring

/-! The matrix below is the already calculated differential, not a new
whole-state return. The generic scalar-dyad identities retain all its terms. -/

/-- The dyad of the same two points used to evaluate the kernel. -/
-- Review role: SUPPORT | KernelMixedResponse.dyad
def dyad (z w : n → ℂ) : Matrix n n ℂ := fun i j => z i * star (w j)

-- Review role: SUPPORT | KernelMixedResponse.dyad_mulVec
theorem dyad_mulVec (z w x : n → ℂ) :
    (dyad z w).mulVec x = overlap x w • z := by
  ext i
  simp only [dyad, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, overlap]
  simp_rw [mul_assoc, mul_comm (star (w _))]
  rw [← Finset.mul_sum]
  ring

-- Review role: SUPPORT | KernelMixedResponse.dyad_trace
theorem dyad_trace (z w : n → ℂ) : (dyad z w).trace = overlap z w := rfl

omit [Fintype n] in
-- Review role: SUPPORT | KernelMixedResponse.dyad_adjoint
theorem dyad_adjoint (z w : n → ℂ) : (dyad z w).conjTranspose = dyad w z := by
  ext i j
  simp [dyad, Matrix.conjTranspose_apply, mul_comm]

-- Review role: SUPPORT | KernelMixedResponse.dyad_square
theorem dyad_square (z w : n → ℂ) :
    dyad z w * dyad z w = overlap z w • dyad z w := by
  ext i j
  simp only [Matrix.mul_apply, dyad, Matrix.smul_apply, smul_eq_mul, overlap]
  calc
    ∑ k, z i * star (w k) * (z k * star (w j)) =
        ∑ k, (z k * star (w k)) * (z i * star (w j)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := (Finset.sum_mul ..).symm

variable [DecidableEq n]

/-- Algebraic form of the mixed kernel differential. Its two coefficients
are supplied by the differentiated kernel in `mixedOperator` below. -/
-- Review role: SUPPORT | KernelMixedResponse.scalarDyad
def scalarDyad (a b : ℂ) (z w : n → ℂ) : Matrix n n ℂ :=
  a • 1 + b • dyad z w

-- Review role: SUPPORT | KernelMixedResponse.scalarDyad_pairing
theorem scalarDyad_pairing (a b : ℂ) (z w u v : n → ℂ) :
    overlap ((scalarDyad a b z w).mulVec u) v =
      a * overlap u v + b * overlap u w * overlap z v := by
  rw [scalarDyad, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dyad_mulVec]
  have hadd (x y : n → ℂ) : overlap (x + y) v = overlap x v + overlap y v := by
    simp [overlap, add_mul, Finset.sum_add_distrib]
  have hsmul (c : ℂ) (x : n → ℂ) : overlap (c • x) v = c * overlap x v := by
    simp [overlap, Finset.mul_sum, mul_assoc]
  rw [hadd, hsmul, hsmul, hsmul]
  ring

/-- Identity coefficient calculated from the kernel of degree m+2. -/
-- Review role: SUPPORT | KernelMixedResponse.scalarCoefficient
def scalarCoefficient (compact : Bool) (m : ℕ) (z w : n → ℂ) : ℂ :=
  if compact then (m + 2 : ℂ) * (1 + overlap z w) ^ (m + 1)
  else (m + 2 : ℂ) / (1 - overlap z w) ^ (m + 3)

/-- Dyad coefficient calculated from the same kernel of degree m+2. -/
-- Review role: SUPPORT | KernelMixedResponse.pairCoefficient
def pairCoefficient (compact : Bool) (m : ℕ) (z w : n → ℂ) : ℂ :=
  if compact then (m + 2 : ℂ) * (m + 1 : ℂ) * (1 + overlap z w) ^ m
  else (m + 2 : ℂ) * (m + 3 : ℂ) / (1 - overlap z w) ^ (m + 4)

/-- Matrix representation of the actual mixed kernel derivative. -/
-- Review role: BRIDGE | KernelMixedResponse.mixedOperator
def mixedOperator (compact : Bool) (m : ℕ) (z w : n → ℂ) : Matrix n n ℂ :=
  scalarDyad (scalarCoefficient compact m z w) (pairCoefficient compact m z w) z w

/-- Both branches' already proved derivative is precisely this matrix pairing. -/
-- Review role: BRIDGE | KernelMixedResponse.kernel_mixed_operator
theorem kernel_mixed_operator (compact : Bool) (m : ℕ) (z w u v : n → ℂ)
    (hchart : compact = false → 1 - overlap z w ≠ 0) :
    HasDerivAt (fun t : ℝ => firstResponse compact (m + 2) (z + t • u) w v)
      (overlap ((mixedOperator compact m z w).mulVec u) v) 0 := by
  convert kernel_mixed_derivative compact m z w u v hchart using 1
  rw [mixedOperator, scalarDyad_pairing]
  cases compact <;> simp only [scalarCoefficient, pairCoefficient, Bool.false_eq_true,
    ↓reduceIte, Nat.cast_add, Nat.cast_ofNat] <;> ring

omit [Fintype n] in
-- Review role: SUPPORT | KernelMixedResponse.scalarDyad_adjoint
theorem scalarDyad_adjoint (a b : ℂ) (z w : n → ℂ) :
    (scalarDyad a b z w).conjTranspose = scalarDyad (star a) (star b) w z := by
  simp [scalarDyad, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, dyad_adjoint]

open ReturnReconstruction CommutatorSelection

omit [Fintype n] in
/-- The Hermitian part retains the symmetric dyad; it is not silently
replaced by a scalar matrix. -/
-- Review role: BRIDGE | KernelMixedResponse.scalarDyad_selfPart
theorem scalarDyad_selfPart (a b : ℂ) (z w : n → ℂ) :
    selfPart (scalarDyad a b z w) =
      (a.re : ℂ) • 1 + (1 / 2 : ℂ) • (b • dyad z w + star b • dyad w z) := by
  rw [selfPart, scalarDyad_adjoint]
  have ha : (1 / 2 : ℂ) * (a + star a) = (a.re : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  unfold scalarDyad
  calc
    _ = ((1 / 2 : ℂ) * (a + star a)) • 1 +
        (1 / 2 : ℂ) • (b • dyad z w + star b • dyad w z) := by module
    _ = _ := by rw [ha]

omit [Fintype n] in
/-- The skew dyad uses the same evaluation pair, with its calculated
complex coefficient absorbed into the first member. -/
-- Review role: BRIDGE | KernelMixedResponse.scalarDyad_skewPart
theorem scalarDyad_skewPart (a b : ℂ) (z w : n → ℂ) :
    skewPart (scalarDyad a b z w) =
      (Complex.I * (a.im : ℂ)) • 1 + pairBlock ((b / 2) • z) w := by
  rw [skewPart, scalarDyad_adjoint]
  have ha : (1 / 2 : ℂ) * (a - star a) = Complex.I * (a.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  have hp : (1 / 2 : ℂ) • (b • dyad z w - star b • dyad w z) =
      pairBlock ((b / 2) • z) w := by
    ext i j
    simp [dyad, pairBlock, star_div₀, star_mul]
    ring
  unfold scalarDyad
  calc
    _ = ((1 / 2 : ℂ) * (a - star a)) • 1 +
        (1 / 2 : ℂ) • (b • dyad z w - star b • dyad w z) := by module
    _ = _ := by rw [ha, hp]

omit [DecidableEq n] in
-- Review role: SUPPORT | KernelMixedResponse.overlap_swap
theorem overlap_swap (z w : n → ℂ) : overlap w z = star (overlap z w) := by
  simp [overlap, mul_comm]

omit [DecidableEq n] in
-- Review role: SUPPORT | KernelMixedResponse.scaled_pairBlock_trace
theorem scaled_pairBlock_trace (b : ℂ) (z w : n → ℂ) :
    (pairBlock ((b / 2) • z) w).trace = Complex.I * ((b * overlap z w).im : ℂ) := by
  have hp : pairBlock ((b / 2) • z) w =
      (1 / 2 : ℂ) • (b • dyad z w - star b • dyad w z) := by
    ext i j
    simp [pairBlock, dyad, star_div₀, star_mul]
    ring
  rw [hp, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, dyad_trace, dyad_trace, overlap_swap z w]
  change (1 / 2 : ℂ) * (b * overlap z w - star b * star (overlap z w)) = _
  rw [← star_mul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Exact connection with the full intrinsic generator. The central remainder
is computed, rather than discarded or used to renormalize the kernel. -/
-- Review role: BRIDGE | KernelMixedResponse.scalarDyad_skew_generator
theorem scalarDyad_skew_generator (a b : ℂ) (z w : n → ℂ) :
    skewPart (scalarDyad a b z w) =
      tangentGenerator ((b / 2) • z) w +
        (Complex.I * ((a - b * overlap z w).im : ℂ)) • 1 := by
  rw [scalarDyad_skewPart, tangentGenerator, scaled_pairBlock_trace]
  have hphase : Complex.I * (a.im : ℂ) =
      Complex.I * ((b * overlap z w).im : ℂ) +
        Complex.I * ((a - b * overlap z w).im : ℂ) := by
    simp only [Complex.sub_im, Complex.ofReal_sub]
    ring
  rw [hphase]
  module

/-- For the natural pair obtained from the kernel differential, the computed
central term is exactly the obstruction to identification with its full Q. -/
-- Review role: BRIDGE | KernelMixedResponse.scalarDyad_skew_generator_iff
theorem scalarDyad_skew_generator_iff [Nonempty n] (a b : ℂ) (z w : n → ℂ) :
    skewPart (scalarDyad a b z w) = tangentGenerator ((b / 2) • z) w ↔
      (a - b * overlap z w).im = 0 := by
  rw [scalarDyad_skew_generator]
  constructor
  · intro h
    have hc : (Complex.I * ((a - b * overlap z w).im : ℂ)) •
        (1 : Matrix n n ℂ) = 0 := add_left_cancel (h.trans (add_zero _).symm)
    let i : n := Classical.choice inferInstance
    have hi := congrArg (fun M : Matrix n n ℂ => M i i) hc
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at hi
    exact_mod_cast (mul_eq_zero.mp hi).resolve_left Complex.I_ne_zero
  · intro h
    simp [h]

/-- The mixed response has its own exact quadratic. Its two roots are
complex kernel coefficients; this is not a scalar-square identity for Q. -/
-- Review role: BRIDGE | KernelMixedResponse.scalarDyad_quadratic
theorem scalarDyad_quadratic (a b : ℂ) (z w : n → ℂ) :
    (scalarDyad a b z w - a • 1) *
      (scalarDyad a b z w - (a + b * overlap z w) • 1) = 0 := by
  have h₁ : scalarDyad a b z w - a • 1 = b • dyad z w := by
    unfold scalarDyad
    abel
  have h₂ : scalarDyad a b z w - (a + b * overlap z w) • 1 =
      b • dyad z w - (b * overlap z w) • 1 := by
    unfold scalarDyad
    module
  rw [h₁, h₂, mul_sub]
  simp only [smul_mul_assoc, mul_smul_comm, dyad_square, mul_one, smul_smul]
  module

/-- Specialize the intrinsic-generator connection to the calculated kernel
coefficients. No pair factorization is supplied by the caller. -/
-- Review role: BRIDGE | KernelMixedResponse.kernel_mixed_skew_generator
theorem kernel_mixed_skew_generator (compact : Bool) (m : ℕ) (z w : n → ℂ) :
    skewPart (mixedOperator compact m z w) =
      tangentGenerator ((pairCoefficient compact m z w / 2) • z) w +
        (Complex.I * ((scalarCoefficient compact m z w -
          pairCoefficient compact m z w * overlap z w).im : ℂ)) • 1 :=
  scalarDyad_skew_generator _ _ z w

omit [DecidableEq n] in
/-- Evaluate the entire central coefficient from the signed kernel. -/
-- Review role: BRIDGE | KernelMixedResponse.kernel_central_coefficient
theorem kernel_central_coefficient (compact : Bool) (m : ℕ) (z w : n → ℂ)
    (hchart : compact = false → 1 - overlap z w ≠ 0) :
    scalarCoefficient compact m z w - pairCoefficient compact m z w * overlap z w =
      if compact then
        (m + 2 : ℂ) * (1 + overlap z w) ^ m * (1 - (m : ℂ) * overlap z w)
      else
        (m + 2 : ℂ) * (1 - (m + 4 : ℂ) * overlap z w) /
          (1 - overlap z w) ^ (m + 4) := by
  cases compact
  · have hb := hchart rfl
    simp only [scalarCoefficient, pairCoefficient, Bool.false_eq_true, ↓reduceIte]
    field_simp [hb]
    simp only [pow_add]
    ring
  · simp only [scalarCoefficient, pairCoefficient, ↓reduceIte, pow_succ]
    ring

omit [DecidableEq n] in
-- Review role: SUPPORT | KernelMixedResponse.dyad_transport
theorem dyad_transport (R : Matrix n n ℂ) (z w : n → ℂ) :
    dyad (R.mulVec z) (R.mulVec w) = R * dyad z w * R.conjTranspose := by
  change Matrix.vecMulVec (R.mulVec z) (star (R.mulVec w)) =
    R * Matrix.vecMulVec z (star w) * R.conjTranspose
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose, star_star]

/-- Exact return of the same explicit kernel supplies transport of its
calculated mixed response. Covariance is a conclusion, not a new input.
The mixed differential is transported by R; it is not identified with R. -/
-- Review role: BRIDGE | KernelMixedResponse.mixed_transport_of_kernel_return
theorem mixed_transport_of_kernel_return (compact : Bool) (m : ℕ)
    (R : Matrix n n ℂ)
    (hreturn : ∀ x y, kernel compact (m + 2) (R.mulVec x) (R.mulVec y) =
      kernel compact (m + 2) x y) (z w : n → ℂ) :
    mixedOperator compact m (R.mulVec z) (R.mulVec w) =
      R * mixedOperator compact m z w * R.conjTranspose := by
  have hR := (KernelReturnRigidity.kernel_return_iff_unitary compact (m + 2)
    (by omega) R).mp hreturn
  have hR' : R * R.conjTranspose = 1 := mul_eq_one_comm.mp hR
  have hov : overlap (R.mulVec z) (R.mulVec w) = overlap z w := by
    have h := KernelSectionTransport.overlap_adjoint R.conjTranspose z (R.mulVec w)
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, hR,
      Matrix.one_mulVec] using h
  simp only [mixedOperator, scalarDyad, scalarCoefficient, pairCoefficient, hov,
    dyad_transport, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hR']

end Drk.FPL.KernelMixedResponse
