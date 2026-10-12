import Drk.Papers.NoFreeParameters.RealKernelTransportLift
import Drk.Papers.NoFreeParameters.KernelMixedResponse

/-!
The mixed logarithmic jet of the SAME scalar kernel removes arbitrary
nonzero endpoint gauges, including their phase derivatives. This is a real
directional calculation: no holomorphic tangent transport is assumed.
For the actual signed chart kernels its normalized-origin value is exactly
p times the original Hermitian overlap, with the original normalization.
Consequently preservation of this mixed jet by a real chart equivalence
forces compatibility with the spatial complex structure.

This spatial structure is NOT identified with the finite reproductive
return Q or with its generated Euler algebra. Nor is a scalar-kernel jet
identification with an arbitrary H/O realization inferred from the datum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.KernelMixedJetGauge

open KernelJetCarrier

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ

local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

/-- The quotient-rule combination appearing in a mixed logarithmic jet. -/
-- Review role: SUPPORT | KernelMixedJetGauge.jetRatio
def jetRatio (k k₁ k₂ k₁₂ : ℂ) : ℂ := k₁₂ / k - k₁ * k₂ / k ^ 2

/-- Every endpoint gauge term cancels, including the mixed product of the
first derivatives of the two gauges. No reality restriction is imposed. -/
-- Review role: MAIN | KernelMixedJetGauge.endpoint_gauge_cancellation
theorem endpoint_gauge_cancellation (k k₁ k₂ k₁₂ a b a₁ b₁ : ℂ)
    (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    jetRatio (a * b * k)
      (a₁ * b * k + a * b * k₁)
      (a * b₁ * k + a * b * k₂)
      (a₁ * b₁ * k + a₁ * b * k₂ + a * b₁ * k₁ + a * b * k₁₂) =
        jetRatio k k₁ k₂ k₁₂ := by
  unfold jetRatio
  field_simp
  ring

section RealBase
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real directional mixed logarithmic jet at the normalized chart origin.
Applications calculate the derivatives; no formal interchange of limits is used. -/
-- Review role: SUPPORT | KernelMixedJetGauge.mixedJet
def mixedJet (K : E → E → ℂ) (u v : E) : ℂ :=
  jetRatio (K 0 0)
    (deriv (fun s : ℝ => K (s • u) 0) 0)
    (deriv (fun t : ℝ => K 0 (t • v)) 0)
    (deriv (fun s : ℝ => deriv (fun t : ℝ => K (s • u) (t • v)) 0) 0)

/-- Endpoint convention used throughout the actual scalar section transport. -/
-- Review role: SUPPORT | KernelMixedJetGauge.weightedKernel
def weightedKernel (a : E → ℂ) (K : E → E → ℂ) (x y : E) : ℂ :=
  a x * star (a y) * K x y
/-- Conjugating the scalar kernel conjugates the entire mixed jet. No
complex-linearity is imposed on the real base or its tangent directions. -/
-- Review role: BRIDGE | KernelMixedJetGauge.mixedJet_conjugate
theorem mixedJet_conjugate (K : E → E → ℂ) (u v : E) :
    mixedJet (fun x y => star (K x y)) u v = star (mixedJet K u v) := by
  simp only [mixedJet, deriv.star, jetRatio, star_sub, star_div₀, star_pow, star_mul]
  ring

/-- Pullback along a real linear chart map transports the actual derivative
arguments. This requires no a priori complex compatibility of the map. -/
-- Review role: BRIDGE | KernelMixedJetGauge.mixedJet_pullback
theorem mixedJet_pullback (K : E → E → ℂ) (U : E →ₗ[ℝ] E) (u v : E) :
    mixedJet (fun x y => K (U x) (U y)) u v = mixedJet K (U u) (U v) := by
  simp only [mixedJet, map_zero, map_smul]

end RealBase

variable {n : Type*} [Fintype n]

private theorem overlap_ray (u v : n → ℂ) (s : ℝ) :
    overlap (s • u) v = (s : ℂ) * overlap u v := by
  simp [overlap, Complex.real_smul, Finset.mul_sum, mul_assoc]

private theorem linear_ray_derivative (c : ℂ) :
    HasDerivAt (fun s : ℝ => (s : ℂ) * c) c 0 := by
  simpa only [one_mul] using
    (((hasDerivAt_id (0 : ℂ)).mul_const c).comp_ofReal (z := (0 : ℝ)))

private theorem canonical_mixed_derivative (compact : Bool) (p : ℕ) (u v : n → ℂ) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
      kernel compact p (s • u) (t • v)) 0) ((p : ℂ) * overlap u v) 0 := by
  have he (s : ℝ) : deriv (fun t : ℝ => kernel compact p (s • u) (t • v)) 0 =
      (s : ℂ) * ((p : ℂ) * overlap u v) := by
    rw [(kernel_first_derivative compact p (s • u) v).deriv]
    simp only [jet, overlap_ray]
    ring
  simp_rw [he]
  exact linear_ray_derivative _

/-- Both signed kernels supply the SAME complete metric-and-phase jet,
for every degree, including the degenerate degree-zero control. -/
-- Review role: MAIN | KernelMixedJetGauge.actual_mixedJet
theorem actual_mixedJet (compact : Bool) (p : ℕ) (u v : n → ℂ) :
    mixedJet (kernel compact p) u v = (p : ℂ) * overlap u v := by
  unfold mixedJet
  rw [(canonical_mixed_derivative compact p u v).deriv]
  have h₂ : deriv (fun t : ℝ => kernel compact p 0 (t • v)) 0 = 0 := by
    rw [(kernel_first_derivative compact p 0 v).deriv]
    simp [jet]
  simp [jetRatio, h₂]

/-- The derivatives of an arbitrary nonvanishing endpoint gauge cancel in
the evaluated actual kernel itself, not just in an abstract jet certificate. -/
-- Review role: MAIN | KernelMixedJetGauge.actual_weighted_mixedJet
theorem actual_weighted_mixedJet (compact : Bool) (p : ℕ)
    (a : (n → ℂ) → ℂ) (u v : n → ℂ) (a₁ a₂ : ℂ)
    (ha : a 0 ≠ 0)
    (h₁ : HasDerivAt (fun s : ℝ => a (s • u)) a₁ 0)
    (h₂ : HasDerivAt (fun t : ℝ => a (t • v)) a₂ 0) :
    mixedJet (weightedKernel a (kernel compact p)) u v =
      (p : ℂ) * overlap u v := by
  have he (s : ℝ) : deriv (fun t : ℝ =>
      weightedKernel a (kernel compact p) (s • u) (t • v)) 0 =
        a (s • u) * star a₂ +
          (a (s • u) * star (a 0)) * ((s : ℂ) * ((p : ℂ) * overlap u v)) := by
    have hd := ((h₂.star.const_mul (a (s • u))).mul
      (kernel_first_derivative compact p (s • u) v)).deriv
    convert hd using 1
    simp only [zero_smul, kernel_origin, mul_one, jet, overlap_ray]
    ring
  have hmix : deriv (fun s : ℝ => deriv (fun t : ℝ =>
      weightedKernel a (kernel compact p) (s • u) (t • v)) 0) 0 =
      a₁ * star a₂ + a 0 * star (a 0) * ((p : ℂ) * overlap u v) := by
    have hd := ((h₁.mul_const (star a₂)).add
      ((h₁.mul_const (star (a 0))).mul (linear_ray_derivative
        ((p : ℂ) * overlap u v)))).deriv
    simp_rw [he]
    simpa only [Pi.add_apply, Pi.mul_apply, zero_smul, Complex.ofReal_zero,
      zero_mul, mul_zero, zero_add] using hd
  have hfirst : deriv (fun s : ℝ =>
      weightedKernel a (kernel compact p) (s • u) 0) 0 = a₁ * star (a 0) := by
    simpa [weightedKernel] using (h₁.mul_const (star (a 0))).deriv
  have hsecond : deriv (fun t : ℝ =>
      weightedKernel a (kernel compact p) 0 (t • v)) 0 = a 0 * star a₂ := by
    simpa only [zero_smul, Complex.ofReal_zero, zero_mul, mul_zero, add_zero] using he 0
  unfold mixedJet
  rw [hfirst, hsecond, hmix]
  simp only [weightedKernel, kernel_origin, mul_one]
  have hc := endpoint_gauge_cancellation 1 0 0 ((p : ℂ) * overlap u v)
    (a 0) (star (a 0)) a₁ (star a₂) one_ne_zero ha (star_ne_zero.mpr ha)
  simpa [jetRatio] using hc

/-- The conjugating scalar category keeps the opposite phase jet after the
same arbitrary endpoint gauge cancellation. It is not ordinary preservation. -/
-- Review role: MAIN | KernelMixedJetGauge.actual_conjugating_weighted_mixedJet
theorem actual_conjugating_weighted_mixedJet (compact : Bool) (p : ℕ)
    (a : (n → ℂ) → ℂ) (u v : n → ℂ) (a₁ a₂ : ℂ)
    (ha : a 0 ≠ 0)
    (h₁ : HasDerivAt (fun s : ℝ => a (s • u)) a₁ 0)
    (h₂ : HasDerivAt (fun t : ℝ => a (t • v)) a₂ 0) :
    mixedJet (weightedKernel a (fun x y => star (kernel compact p x y))) u v =
      star ((p : ℂ) * overlap u v) := by
  have he : weightedKernel a (fun x y => star (kernel compact p x y)) =
      fun x y => star (weightedKernel (fun z => star (a z)) (kernel compact p) x y) := by
    funext x y
    simp only [weightedKernel, star_mul, star_star]
    ring
  rw [he, mixedJet_conjugate,
    actual_weighted_mixedJet compact p (fun z => star (a z)) u v
      (star a₁) (star a₂) (star_ne_zero.mpr ha) h₁.star h₂.star]

/-- A real chart transport preserving the same complete mixed jet preserves
both the real metric and imaginary phase pairing. Neither part is discarded. -/
-- Review role: MAIN | KernelMixedJetGauge.overlap_of_mixedJet_transport
theorem overlap_of_mixedJet_transport (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : (n → ℂ) ≃ₗ[ℝ] (n → ℂ))
    (hjet : ∀ u v, mixedJet (kernel compact p) (U u) (U v) =
      mixedJet (kernel compact p) u v) (u v : n → ℂ) :
    overlap (U u) (U v) = overlap u v := by
  have h := hjet u v
  rw [actual_mixedJet, actual_mixedJet] at h
  exact mul_left_cancel₀ (by exact_mod_cast hp : (p : ℂ) ≠ 0) h

/-- Compatibility with the SPATIAL complex structure follows from the
calculated metric-and-phase jet, even for a merely real-linear transport.
This is not a statement identifying the return matrix Q with multiplication by i. -/
-- Review role: MAIN | KernelMixedJetGauge.complex_smul_of_mixedJet_transport
theorem complex_smul_of_mixedJet_transport [DecidableEq n]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : (n → ℂ) ≃ₗ[ℝ] (n → ℂ))
    (hjet : ∀ u v, mixedJet (kernel compact p) (U u) (U v) =
      mixedJet (kernel compact p) u v) (c : ℂ) (u : n → ℂ) :
    U (c • u) = c • U u :=
  RealKernelTransportLift.map_complex_smul_of_overlap U
    (overlap_of_mixedJet_transport compact p hp U hjet) c u

end Drk.FPL.KernelMixedJetGauge
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
