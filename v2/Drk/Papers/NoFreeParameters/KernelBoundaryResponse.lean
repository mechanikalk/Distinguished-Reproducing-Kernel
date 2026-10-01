-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.C7Euler
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Compute a response from the explicit negative kernel formula in the working
FPL supplements, instead of supplying channel containment as a structure field.

The source has weight three on C². The endpoint differentiation below works
at every positive integer weight and in an arbitrary complex inner-product
space. Its real/imaginary responses define the calculated contact-horizontal
subspace. The source's geometric phase return acts by a common unit scalar.

This is a calculation of that kernel comparison and geometric transport.
The working source does NOT identify this transport with the pair-valued
whole-state closure action. No new regularized whole-state integral, intrinsic
admitted boundary, or datum-to-C7 theorem is asserted here. In particular,
directions retained outside a seed orbit are not declared kernel defects.

Lean's inner product is linear in its SECOND entry. Accordingly the
holomorphic first-endpoint kernel is (1 - ⟪w,z⟫)^(-p).
-/

noncomputable section
namespace Drk.FPL.KernelBoundaryResponse

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H

local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v

/-- Positive weight p=m+1; m=2 is the weight-three source formula. -/
-- Review role: SUPPORT | KernelBoundaryResponse.kernel
def kernel (m : ℕ) (z w : H) : ℂ := (1 - inner ℂ w z)⁻¹ ^ (m + 1)

/-- Derivative of the actual kernel formula in its first endpoint. -/
-- Review role: SUPPORT | KernelBoundaryResponse.kernelJet
def kernelJet (m : ℕ) (z w v : H) : ℂ :=
  ((m + 1 : ℕ) : ℂ) * (1 - inner ℂ w z)⁻¹ ^ m *
    (inner ℂ w v / (1 - inner ℂ w z) ^ 2)

-- Review role: SUPPORT | KernelBoundaryResponse.kernel_hasDerivAt
theorem kernel_hasDerivAt (m : ℕ) {γ : ℝ → H} {z v w : H}
    (hγ : γ 0 = z) (hd : HasDerivAt γ v 0) (hne : 1 - inner ℂ w z ≠ 0) :
    HasDerivAt (fun t => kernel m (γ t) w) (kernelJet m z w v) 0 := by
  have hi := (hasDerivAt_const (0 : ℝ) w).inner ℂ hd
  have hi' : HasDerivAt (fun t => inner ℂ w (γ t)) (inner ℂ w v) 0 := by
    simpa using hi
  have hb := hi'.const_sub 1
  have hn : 1 - inner ℂ w (γ 0) ≠ 0 := by simpa [hγ] using hne
  have hinv := (hasFDerivAt_inv' (𝕜 := ℝ) hn).comp_hasDerivAt 0 hb
  have hi'' : HasDerivAt (fun t => (1 - inner ℂ w (γ t))⁻¹)
      (inner ℂ w v / (1 - inner ℂ w z) ^ 2) 0 := by
    convert hinv using 1
    change inner ℂ w v / (1 - inner ℂ w z) ^ 2 =
      -((1 - inner ℂ w (γ 0))⁻¹ * (-inner ℂ w v) * (1 - inner ℂ w (γ 0))⁻¹)
    rw [hγ]
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  have hp := hi''.fun_pow (m + 1)
  simpa only [kernel, kernelJet, hγ, Nat.add_sub_cancel] using hp

/-- Logarithmic endpoint response at the diagonal, without choosing a log branch. -/
-- Review role: SUPPORT | KernelBoundaryResponse.logResponse
def logResponse (m : ℕ) (z v : H) : ℂ :=
  (((m + 1 : ℕ) : ℂ) / (1 - inner ℂ z z)) * inner ℂ z v

-- Review role: SUPPORT | KernelBoundaryResponse.diagonal_jet_ratio
theorem diagonal_jet_ratio (m : ℕ) (z v : H) (hne : 1 - inner ℂ z z ≠ 0) :
    kernelJet m z z v / kernel m z z = logResponse m z v := by
  unfold kernelJet kernel logResponse
  generalize hx : 1 - inner ℂ z z = x at *
  simp only [inv_pow]
  field_simp [hne]
  ring

/-- This subspace is calculated from the simultaneous real and phase response. -/
-- Review role: SUPPORT | KernelBoundaryResponse.horizontal
def horizontal (z : H) : Submodule ℂ H := (innerSL ℂ z).ker

-- Review role: SUPPORT | KernelBoundaryResponse.mem_horizontal
theorem mem_horizontal (z v : H) : v ∈ horizontal z ↔ inner ℂ z v = 0 := Iff.rfl

-- Review role: SUPPORT | KernelBoundaryResponse.horizontal_iff_responses_zero
theorem horizontal_iff_responses_zero (m : ℕ) (z v : H)
    (hne : 1 - inner ℂ z z ≠ 0) :
    v ∈ horizontal z ↔ (logResponse m z v).re = 0 ∧ (logResponse m z v).im = 0 := by
  have hp : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [mem_horizontal]
  have he : logResponse m z v = 0 ↔ inner ℂ z v = 0 := by
    exact mul_eq_zero.trans (or_iff_right (div_ne_zero hp hne))
  rw [← he, Complex.ext_iff]
  simp

/-- Geometric common phase preserves the actual kernel, before a response is discarded. -/
-- Review role: SUPPORT | KernelBoundaryResponse.kernel_common_phase
theorem kernel_common_phase (m : ℕ) (c : ℂ) (hc : star c * c = 1) (z w : H) :
    kernel m (c • z) (c • w) = kernel m z w := by
  unfold kernel
  rw [Drk.DRK.PhaseResponse.common_phase_preserves_pairing c hc]

-- Review role: BRIDGE | KernelBoundaryResponse.kernel_isometry
theorem kernel_isometry (m : ℕ) (U : H ≃ₗᵢ[ℂ] H) (z w : H) :
    kernel m (U z) (U w) = kernel m z w := by
  simp only [kernel, U.inner_map_map]

-- Review role: BRIDGE | KernelBoundaryResponse.horizontal_isometry
theorem horizontal_isometry (U : H ≃ₗᵢ[ℂ] H) (z v : H) :
    U v ∈ horizontal (U z) ↔ v ∈ horizontal z := by
  simp only [mem_horizontal, U.inner_map_map]

-- Review role: SUPPORT | KernelBoundaryResponse.horizontal_smul
theorem horizontal_smul (z v : H) (hv : v ∈ horizontal z) (c : ℂ) :
    c • v ∈ horizontal z := (horizontal z).smul_mem c hv

/-- The source's geometric generator κJ, not an identification with the
whole-state action's generator. -/
-- Review role: SUPPORT | KernelBoundaryResponse.geometricGenerator
def geometricGenerator (κ : ℝ) : H →L[ℂ] H := ((κ : ℂ) * Complex.I) • 1

-- Review role: SUPPORT | KernelBoundaryResponse.geometricFlow
def geometricFlow (κ t : ℝ) (v : H) : H :=
  Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • v

-- Review role: SUPPORT | KernelBoundaryResponse.geometricFlow_hasDerivAt_zero
theorem geometricFlow_hasDerivAt_zero (κ : ℝ) (v : H) :
    HasDerivAt (fun t => geometricFlow κ t v) (geometricGenerator κ v) 0 := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt
  simpa [geometricFlow, geometricGenerator] using
    (((h.const_mul (κ : ℂ)).mul_const Complex.I).cexp.smul_const v)

-- Review role: BRIDGE | KernelBoundaryResponse.kernel_geometricFlow
theorem kernel_geometricFlow (m : ℕ) (κ t : ℝ) (z w : H) :
    kernel m (geometricFlow κ t z) (geometricFlow κ t w) = kernel m z w := by
  apply kernel_common_phase
  change starRingEnd ℂ _ * _ = 1
  rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
  norm_num

-- Review role: SUPPORT | KernelBoundaryResponse.scalar_in_real_return_basis
theorem scalar_in_real_return_basis (κ : ℝ) (hκ : κ ≠ 0) (c : ℂ) (u : H) :
    c • u = c.re • u + (c.im / κ) • geometricGenerator κ u := by
  change c • u = (c.re : ℂ) • u + ((c.im / κ : ℝ) : ℂ) •
    (((κ : ℂ) * Complex.I) • u)
  rw [smul_smul, ← add_smul]
  congr 1
  push_cast
  have hk : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  have hm : (c.im : ℂ) / (κ : ℂ) * ((κ : ℂ) * Complex.I) =
      (c.im : ℂ) * Complex.I := by field_simp
  rw [hm]
  exact (Complex.re_add_im c).symm

/-- Coefficient of the computed response along a nonzero seed. This is a
diagnostic decomposition, not a replacement of the closure action by a projection. -/
-- Review role: SUPPORT | KernelBoundaryResponse.coefficient
def coefficient (u v : H) : ℂ := inner ℂ u v / inner ℂ u u

-- Review role: SUPPORT | KernelBoundaryResponse.remainder
def remainder (u v : H) : H := v - coefficient u v • u

-- Review role: SUPPORT | KernelBoundaryResponse.response_decomposition
theorem response_decomposition (u v : H) :
    v = coefficient u v • u + remainder u v := by
  simp [remainder]

-- Review role: SUPPORT | KernelBoundaryResponse.remainder_orthogonal
theorem remainder_orthogonal {u : H} (hu : u ≠ 0) (v : H) :
    inner ℂ u (remainder u v) = 0 := by
  have hn : inner ℂ u u ≠ 0 := inner_self_ne_zero.mpr hu
  simp only [remainder, coefficient, inner_sub_right, inner_smul_right,
    div_mul_cancel₀ _ hn, sub_self]

-- Review role: SUPPORT | KernelBoundaryResponse.remainder_eq_zero_iff
theorem remainder_eq_zero_iff {u : H} (hu : u ≠ 0) (v : H) :
    remainder u v = 0 ↔ ∃ c : ℂ, c • u = v := by
  have hn : inner ℂ u u ≠ 0 := inner_self_ne_zero.mpr hu
  constructor
  · intro h
    exact ⟨coefficient u v, (sub_eq_zero.mp h).symm⟩
  · rintro ⟨c, rfl⟩
    simp only [remainder, coefficient, inner_smul_right,
      mul_div_cancel_right₀ _ hn, sub_self]

/-- The source's geometric phase return transports the entire remainder. -/
-- Review role: SUPPORT | KernelBoundaryResponse.remainder_smul
theorem remainder_smul (u v : H) (c : ℂ) :
    remainder u (c • v) = c • remainder u v := by
  simp only [remainder, coefficient, inner_smul_right, smul_sub, smul_smul]
  congr 2
  ring

-- Review role: SUPPORT | KernelBoundaryResponse.phase_remainder_zero_iff
theorem phase_remainder_zero_iff (u v : H) {c : ℂ} (hc : c ≠ 0) :
    remainder u (c • v) = 0 ↔ remainder u v = 0 := by
  rw [remainder_smul, smul_eq_zero]
  simp [hc]

-- Review role: SUPPORT | KernelBoundaryResponse.phase_factorization_iff
theorem phase_factorization_iff {u : H} (hu : u ≠ 0) (v : H)
    {c : ℂ} (hc : c ≠ 0) :
    (∃ d : ℂ, d • u = c • v) ↔ ∃ d : ℂ, d • u = v := by
  rw [← remainder_eq_zero_iff hu, phase_remainder_zero_iff u v hc,
    remainder_eq_zero_iff hu]

section Coordinates

/-- Centered chart of arbitrary positive complex dimension. -/
-- Review role: SUPPORT | KernelBoundaryResponse.Chart
abbrev Chart (m : ℕ) := EuclideanSpace ℂ (Fin (m + 1))

/-- Arbitrary centered comparison radius. On the negative geometric branch
one uses 0 < ρ < 1; the horizontal calculation needs only ρ ≠ 0. -/
-- Review role: SUPPORT | KernelBoundaryResponse.center
def center (m : ℕ) (ρ : ℝ) : Chart m := PiLp.single 2 0 (ρ : ℂ)

-- Review role: SUPPORT | KernelBoundaryResponse.center_horizontal_iff
theorem center_horizontal_iff (m : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) (v : Chart m) :
    v ∈ horizontal (center m ρ) ↔ v 0 = 0 := by
  rw [mem_horizontal]
  have hr : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  simpa only [center, EuclideanSpace.inner_single_left, Complex.conj_ofReal] using
    (mul_eq_zero.trans (or_iff_right hr) : (ρ : ℂ) * v 0 = 0 ↔ v 0 = 0)

/-- A nonzero interior point on a comparison level, without a boundary limit. -/
-- Review role: SUPPORT | KernelBoundaryResponse.point
def point (m : ℕ) : Chart m := PiLp.single 2 0 (1 / 2)

-- Review role: SUPPORT | KernelBoundaryResponse.point_denominator
theorem point_denominator (m : ℕ) :
    (1 : ℂ) - inner ℂ (point m) (point m) = 3 / 4 := by
  norm_num [point, EuclideanSpace.inner_single_left]

-- Review role: SUPPORT | KernelBoundaryResponse.point_horizontal_iff
theorem point_horizontal_iff (m : ℕ) (v : Chart m) :
    v ∈ horizontal (point m) ↔ v 0 = 0 := by
  rw [mem_horizontal]
  simp [point, EuclideanSpace.inner_single_left]

/-- In one complex base dimension the calculated horizontal response is zero. -/
-- Review role: DIAGNOSTIC | KernelBoundaryResponse.one_horizontal_zero
theorem one_horizontal_zero (v : Chart 0) (hv : v ∈ horizontal (point 0)) : v = 0 := by
  have h := (point_horizontal_iff 0 v).mp hv
  ext i
  fin_cases i
  exact h

-- Review role: SUPPORT | KernelBoundaryResponse.seed
def seed (m : ℕ) : Chart (m + 1) := PiLp.single 2 1 1

-- Review role: SUPPORT | KernelBoundaryResponse.seed_ne_zero
theorem seed_ne_zero (m : ℕ) : seed m ≠ 0 := by simp [seed]

-- Review role: SUPPORT | KernelBoundaryResponse.seed_horizontal
theorem seed_horizontal (m : ℕ) : seed m ∈ horizontal (point (m + 1)) := by
  rw [point_horizontal_iff]
  simp [seed]

-- Review role: DIAGNOSTIC | KernelBoundaryResponse.centered_two_factorization
theorem centered_two_factorization {ρ : ℝ} (hρ : ρ ≠ 0) (v : Chart 1)
    (hv : v ∈ horizontal (center 1 ρ)) : (v 1) • seed 0 = v := by
  have h := (center_horizontal_iff 1 hρ v).mp hv
  ext i
  fin_cases i <;> simp [seed, h]

/-- Calculated u,Qu coefficients on every regular centered response fiber. -/
-- Review role: DIAGNOSTIC | KernelBoundaryResponse.centered_two_return_real_factorization
theorem centered_two_return_real_factorization {ρ : ℝ} (hρ : ρ ≠ 0)
    (v : Chart 1) (hv : v ∈ horizontal (center 1 ρ))
    (c : ℂ) (κ : ℝ) (hκ : κ ≠ 0) :
    c • v = (c * v 1).re • seed 0 +
      ((c * v 1).im / κ) • geometricGenerator κ (seed 0) := by
  calc
    c • v = (c * v 1) • seed 0 := by
      rw [mul_smul, centered_two_factorization hρ v hv]
    _ = _ := scalar_in_real_return_basis κ hκ (c * v 1) (seed 0)

-- Review role: SUPPORT | KernelBoundaryResponse.centeredTwoResponse
def centeredTwoResponse (ρ : ℝ) : Exhaustion.ResponseData (Chart 1) where
  admitted := horizontal (center 1 ρ)
  absorber := Submodule.span ℂ {seed 0}
  absorber_le := Submodule.span_le.mpr (by
    intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    change inner ℂ (center 1 ρ) (seed 0) = 0
    simp [center, seed, EuclideanSpace.inner_single_left])

-- Review role: SUPPORT | KernelBoundaryResponse.centered_two_return_containment
theorem centered_two_return_containment {ρ : ℝ} (hρ : ρ ≠ 0) (c : ℂ) :
    ∀ v ∈ (centeredTwoResponse ρ).admitted,
      c • v ∈ (centeredTwoResponse ρ).absorber := by
  intro v hv
  apply Submodule.mem_span_singleton.mpr
  exact ⟨c * v 1, by rw [mul_smul, centered_two_factorization hρ v hv]⟩

-- Review role: DIAGNOSTIC | KernelBoundaryResponse.centered_two_response_c7
theorem centered_two_response_c7 {ρ : ℝ} (hρ : ρ ≠ 0) :
    (centeredTwoResponse ρ).C7 := by
  apply (centeredTwoResponse ρ).c7_of_return_identity (fun v => Complex.I • v) 0
  · intro v
    simp [smul_smul]
  · exact centered_two_return_containment hρ Complex.I

/-- The two-dimensional base chart supplies the coefficient explicitly.
No C7, containment, rank-one or finite-channel hypothesis occurs. The base
dimension TWO is the scope of this geometric calculation, not a selection output. -/
-- Review role: DIAGNOSTIC | KernelBoundaryResponse.two_horizontal_factorization
theorem two_horizontal_factorization (v : Chart 1) (hv : v ∈ horizontal (point 1)) :
    (v 1) • seed 0 = v := by
  have h := (point_horizontal_iff 1 v).mp hv
  ext i
  fin_cases i <;> simp [seed, h]

-- Review role: DIAGNOSTIC | KernelBoundaryResponse.two_remainder_zero
theorem two_remainder_zero (v : Chart 1) (hv : v ∈ horizontal (point 1)) :
    remainder (seed 0) v = 0 :=
  (remainder_eq_zero_iff (seed_ne_zero 0) v).mpr
    ⟨v 1, two_horizontal_factorization v hv⟩

/-- Exact returned coefficients for the same geometric scalar transport. -/
-- Review role: DIAGNOSTIC | KernelBoundaryResponse.two_return_factorization
theorem two_return_factorization (v : Chart 1) (hv : v ∈ horizontal (point 1)) (c : ℂ) :
    (c * v 1) • seed 0 = c • v := by
  rw [mul_smul, two_horizontal_factorization v hv]

/-- Explicit real coefficients for the requested u,Qu factorization. -/
-- Review role: DIAGNOSTIC | KernelBoundaryResponse.two_return_real_factorization
theorem two_return_real_factorization (v : Chart 1)
    (hv : v ∈ horizontal (point 1)) (c : ℂ) (κ : ℝ) (hκ : κ ≠ 0) :
    c • v = (c * v 1).re • seed 0 +
      ((c * v 1).im / κ) • geometricGenerator κ (seed 0) := by
  rw [← two_return_factorization v hv c]
  exact scalar_in_real_return_basis κ hκ (c * v 1) (seed 0)

-- Review role: DIAGNOSTIC | KernelBoundaryResponse.two_return_exists_real_coefficients
theorem two_return_exists_real_coefficients (c : ℂ) (κ : ℝ) (hκ : κ ≠ 0) :
    ∀ v ∈ horizontal (point 1), ∃ α β : ℝ,
      c • v = α • seed 0 + β • geometricGenerator κ (seed 0) := by
  intro v hv
  exact ⟨(c * v 1).re, (c * v 1).im / κ,
    two_return_real_factorization v hv c κ hκ⟩

-- Review role: SUPPORT | KernelBoundaryResponse.twoResponse
def twoResponse : Exhaustion.ResponseData (Chart 1) where
  admitted := horizontal (point 1)
  absorber := Submodule.span ℂ {seed 0}
  absorber_le := Submodule.span_le.mpr (by
    intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    exact seed_horizontal 0)

/-- Discharge the existing return theorem's containment premise by the
computed coefficient, for this explicitly scoped geometric candidate. -/
-- Review role: SUPPORT | KernelBoundaryResponse.two_return_containment
theorem two_return_containment (c : ℂ) :
    ∀ v ∈ twoResponse.admitted, c • v ∈ twoResponse.absorber := by
  intro v hv
  exact Submodule.mem_span_singleton.mpr
    ⟨c * v 1, two_return_factorization v hv c⟩

/-- Exhaustion is CALCULATED for this kernel-derived geometric horizontal
response in C². It is not a theorem that DRK selects C². -/
-- Review role: DIAGNOSTIC | KernelBoundaryResponse.two_response_c7
theorem two_response_c7 : twoResponse.C7 := by
  apply twoResponse.c7_of_return_identity (fun v => Complex.I • v) 0
  · intro v
    simp [smul_smul]
  · exact two_return_containment Complex.I

/-- A horizontal response in the three-dimensional base chart. This is not
a declaration that it is admitted by a full DRK whole-state construction. -/
-- Review role: SUPPORT | KernelBoundaryResponse.third
def third : Chart 2 := PiLp.single 2 2 1

-- Review role: DIAGNOSTIC | KernelBoundaryResponse.third_horizontal
theorem third_horizontal : third ∈ horizontal (point 2) := by
  rw [point_horizontal_iff]
  simp [third]

-- Review role: DIAGNOSTIC | KernelBoundaryResponse.third_remainder
theorem third_remainder : remainder (seed 1) third = third := by
  simp [remainder, coefficient, seed, third, EuclideanSpace.inner_single_left]

/-- The computed remainder survives geometric phase return although the raw
kernel is preserved. This locates the limit of THIS candidate calculation;
it is not a counterexample to full DRK or a proof that CH³ satisfies it. -/
-- Review role: DIAGNOSTIC | KernelBoundaryResponse.third_remainder_survives
theorem third_remainder_survives {c : ℂ} (hc : c ≠ 0) :
    remainder (seed 1) (c • third) ≠ 0 := by
  rw [remainder_smul, third_remainder]
  exact smul_ne_zero hc (by simp [third])

end Coordinates

end Drk.FPL.KernelBoundaryResponse
