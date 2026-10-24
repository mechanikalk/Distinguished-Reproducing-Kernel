import Drk.Papers.NoFreeParameters.GlobalReturnSuccessor

/-! Exact compact homogeneous kernel return and its all-chart coordinate law.
The retained statements act on section representatives, including labels
outside the original affine chart. -/

noncomputable section
namespace Drk.FPL.CompactHomogeneousReturn

open Matrix KernelJetCarrier KernelSectionTransport GlobalReturnSuccessor
open scoped BigOperators

/-- Homogeneous coordinates, with the affine denominator listed first. -/
-- Review role: SUPPORT | CompactHomogeneousReturn.Homogeneous
abbrev Homogeneous := Fin 3 → ℂ

/-- Reorder the same coordinates into the existing complete return carrier. -/
-- Review role: SUPPORT | CompactHomogeneousReturn.toCarrier
def toCarrier (Z : Homogeneous) : ProjectiveKernelTransport.Carrier (Fin 2) :=
  Sum.elim (fun i => Z i.succ) (fun _ => Z 0)

/-- The lift fixing the denominator coordinate, on every homogeneous vector. -/
-- Review role: SUPPORT | CompactHomogeneousReturn.lift
def lift (U : Matrix (Fin 2) (Fin 2) ℂ) (Z : Homogeneous) : Homogeneous :=
  ![Z 0, (U.mulVec (fun i => Z i.succ)) 0,
    (U.mulVec (fun i => Z i.succ)) 1]

/-- The cubic homogeneous kernel; its restriction is the actual compact kernel. -/
-- Review role: SUPPORT | CompactHomogeneousReturn.homogeneousKernel
def homogeneousKernel (Z W : Homogeneous) : ℂ := overlap Z W ^ 3

/-- Exact agreement with the full matrix already used by the reproductive step. -/
-- Review role: BRIDGE | CompactHomogeneousReturn.lift_eq_fullCarrier
theorem lift_eq_fullCarrier (δ : ℂ) (ν : Fin 2 → ℂ) (Z : Homogeneous) :
    toCarrier (lift (sharedReturn δ ν) Z) =
      (fullCarrier δ ν).mulVec (toCarrier Z) := by
  funext i
  cases i with
  | inl i =>
      fin_cases i <;>
        simp [toCarrier, lift, fullCarrier, IntrinsicDeterminantLine.carrier,
          Matrix.fromBlocks_mulVec]
  | inr i =>
      fin_cases i
      simp [toCarrier, lift, fullCarrier, IntrinsicDeterminantLine.carrier,
        Matrix.fromBlocks_mulVec]

/-- The positive carrier form is the ordinary homogeneous Hermitian pairing. -/
-- Review role: BRIDGE | CompactHomogeneousReturn.carrierForm_eq_overlap
theorem carrierForm_eq_overlap (Z W : Homogeneous) :
    ProjectiveKernelTransport.carrierForm true (toCarrier Z) (toCarrier W) =
      overlap Z W := by
  simp [ProjectiveKernelTransport.carrierForm, toCarrier, overlap,
    Fin.sum_univ_succ]

/-- Exact return of the cubic homogeneous kernel at ALL coordinates, with no
denominator or chart-membership hypothesis. In particular this includes Z0=0. -/
-- Review role: MAIN | CompactHomogeneousReturn.homogeneousKernel_return
theorem homogeneousKernel_return (δ : ℂ) (ν : Fin 2 → ℂ)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    (Z W : Homogeneous) :
    homogeneousKernel (lift (sharedReturn δ ν) Z) (lift (sharedReturn δ ν) W) =
      homogeneousKernel Z W := by
  have h := fullCarrier_preservesForm true δ ν hδ hν (toCarrier Z) (toCarrier W)
  rw [← lift_eq_fullCarrier, ← lift_eq_fullCarrier,
    carrierForm_eq_overlap, carrierForm_eq_overlap] at h
  exact congrArg (fun a : ℂ => a ^ 3) h

/-- The same adjoint pullback transports homogeneous coherent sections even
when either label is outside the original affine chart. -/
-- Review role: MAIN | CompactHomogeneousReturn.homogeneous_section_transport
theorem homogeneous_section_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (Z W : Homogeneous) :
    homogeneousKernel (lift U.conjTranspose Z) W = homogeneousKernel Z (lift U W) := by
  have h := overlap_adjoint U (fun i => Z i.succ) (fun i => W i.succ)
  simp only [overlap, Fin.sum_univ_two] at h
  unfold homogeneousKernel
  congr 1
  simp only [overlap, Fin.sum_univ_succ, lift, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
  simpa only [Fin.succ_zero_eq_one] using congrArg (fun a : ℂ => Z 0 * star (W 0) + a) h

/-- The kernel carries cubic weight in each homogeneous representative.
This is its bundle-coordinate law, not literal scalar descent to CP2. -/
-- Review role: MAIN | CompactHomogeneousReturn.homogeneousKernel_scale
theorem homogeneousKernel_scale (a b : ℂ) (Z W : Homogeneous) :
    homogeneousKernel (a • Z) (b • W) =
      a ^ 3 * star b ^ 3 * homogeneousKernel Z W := by
  have h : overlap (a • Z) (b • W) = (a * star b) * overlap Z W := by
    simp only [overlap, Pi.smul_apply, smul_eq_mul, StarMul.star_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [homogeneousKernel, h, mul_pow]

/-- Normalization in ANY of the three affine charts. -/
-- Review role: SUPPORT | CompactHomogeneousReturn.normalizeAt
def normalizeAt (j : Fin 3) (Z : Homogeneous) : Homogeneous := (Z j)⁻¹ • Z

/-- Kernel-coordinate identity in any pair of affine charts, retaining both
endpoint multipliers. It includes the charts covering the old infinity line. -/
-- Review role: MAIN | CompactHomogeneousReturn.kernel_all_charts
theorem kernel_all_charts (j k : Fin 3) (Z W : Homogeneous)
    (hj : Z j ≠ 0) (hk : W k ≠ 0) :
    homogeneousKernel Z W = (Z j) ^ 3 * star (W k) ^ 3 *
      homogeneousKernel (normalizeAt j Z) (normalizeAt k W) := by
  simp only [normalizeAt, homogeneousKernel_scale, star_inv₀]
  have hj3 : (Z j) ^ 3 ≠ 0 := pow_ne_zero _ hj
  have hk3 : star (W k) ^ 3 ≠ 0 := pow_ne_zero _ (star_ne_zero.mpr hk)
  field_simp [hj, star_ne_zero.mpr hk]
  exact (mul_div_cancel_right₀ _ (star_ne_zero.mpr hk)).symm

end Drk.FPL.CompactHomogeneousReturn
