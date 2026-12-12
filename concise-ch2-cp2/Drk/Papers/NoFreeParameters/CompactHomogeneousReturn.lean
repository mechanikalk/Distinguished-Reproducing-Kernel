import Drk.Papers.NoFreeParameters.CompactKernelChartTransition
import Drk.Papers.NoFreeParameters.GlobalReturnSuccessor

/-!
The constructed compact return acts on the full homogeneous three-carrier,
including the hyperplane absent from the original affine chart. Its cubic
kernel is preserved exactly there. The carrier action and the affine section
action are the SAME calculated return; no compact/noncompact comparison or
new return matrix is assumed.

The cubic expressions are homogeneous section representatives. They obey the
degree-three change of representative, and therefore are not claimed to be
scalar-valued functions on projective points. This file supplies algebraic
identities on all three coordinate charts, not projective-space topology, a
global measure, or an independently constructed line bundle.
-/

noncomputable section
namespace Drk.FPL.CompactHomogeneousReturn

open Matrix KernelJetCarrier KernelSectionTransport GlobalReturnSuccessor
open CompactCubicSections CompactKernelChartTransition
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

/-- Restricting this global homogeneous expression recovers the literal
compact kernel rather than a normalized or projectively corrected kernel. -/
-- Review role: BRIDGE | CompactHomogeneousReturn.homogeneousKernel_affine
theorem homogeneousKernel_affine (z w : Fin 2 → ℂ) :
    homogeneousKernel ![1, z 0, z 1] ![1, w 0, w 1] = kernel true 3 z w := by
  simp [homogeneousKernel, kernel, overlap, Fin.sum_univ_succ]

/-- The lift restricts to the actual affine label return. -/
-- Review role: BRIDGE | CompactHomogeneousReturn.lift_affine
theorem lift_affine (U : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    lift U ![1, z 0, z 1] = ![1, (U.mulVec z) 0, (U.mulVec z) 1] := by
  have hz : (fun i : Fin 2 => (![1, z 0, z 1] : Homogeneous) i.succ) = z := by
    ext i
    fin_cases i <;> rfl
  simp only [lift, Matrix.cons_val_zero, hz]

/-- The lift respects the equivalence of homogeneous representatives. -/
-- Review role: BRIDGE | CompactHomogeneousReturn.lift_smul
theorem lift_smul (U : Matrix (Fin 2) (Fin 2) ℂ) (a : ℂ) (Z : Homogeneous) :
    lift U (a • Z) = a • lift U Z := by
  have htail : (fun i : Fin 2 => (a • Z) i.succ) =
      a • (fun i : Fin 2 => Z i.succ) := rfl
  simp only [lift, htail, Matrix.mulVec_smul]
  ext i
  fin_cases i <;> rfl

private theorem lift_tail (U : Matrix (Fin 2) (Fin 2) ℂ) (Z : Homogeneous) :
    (fun i : Fin 2 => lift U Z i.succ) = U.mulVec (fun i => Z i.succ) := by
  ext i
  fin_cases i <;> rfl

/-- The existing adjoint inverse works on every homogeneous representative. -/
-- Review role: BRIDGE | CompactHomogeneousReturn.lift_inverse
theorem lift_inverse (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (Z : Homogeneous) :
    lift U.conjTranspose (lift U Z) = Z := by
  change ![lift U Z 0, (U.conjTranspose.mulVec (fun i => lift U Z i.succ)) 0,
    (U.conjTranspose.mulVec (fun i => lift U Z i.succ)) 1] = Z
  rw [lift_tail, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  ext i
  fin_cases i <;> rfl

private theorem lift_zero (U : Matrix (Fin 2) (Fin 2) ℂ) : lift U 0 = 0 := by
  change ![0, (U.mulVec 0) 0, (U.mulVec 0) 1] = 0
  simp

/-- Nonzero projective representatives remain nonzero under the same return. -/
-- Review role: MAIN | CompactHomogeneousReturn.actual_lift_ne_zero
theorem actual_lift_ne_zero (δ : ℂ) (ν : Fin 2 → ℂ)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    (Z : Homogeneous) (hZ : Z ≠ 0) : lift (sharedReturn δ ν) Z ≠ 0 := by
  intro hz
  have h := lift_inverse (sharedReturn δ ν) (sharedReturn_unitary δ ν hδ hν) Z
  rw [hz, lift_zero] at h
  apply hZ
  exact h.symm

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

/-- The actual compact successor's pullback is the affine restriction of
this homogeneous section transport. -/
-- Review role: MAIN | CompactHomogeneousReturn.actual_section_transport_affine
theorem actual_section_transport_affine (δ : ℂ) (ν z w : Fin 2 → ℂ) :
    homogeneousKernel (lift (sharedReturn δ ν).conjTranspose ![1, z 0, z 1])
        ![1, w 0, w 1] =
      (pullback (sharedReturn δ ν) (kernelSection true 3 w)) z := by
  rw [lift_affine, homogeneousKernel_affine]
  rfl

/-- The complete ten-coefficient representative belonging to a homogeneous
kernel label. This includes labels at infinity. -/
-- Review role: SUPPORT | CompactHomogeneousReturn.homogeneousCoefficients
def homogeneousCoefficients (W : Homogeneous) (i : Fin 10) : ℂ :=
  weights i * star (W 0) ^ (3 - firstDegree i - secondDegree i) *
    star (W 1) ^ firstDegree i * star (W 2) ^ secondDegree i

/-- Every homogeneous coherent section belongs to the same degree-three,
ten-coefficient carrier already obtained from the affine compact kernel. -/
-- Review role: MAIN | CompactHomogeneousReturn.homogeneousKernel_eq_cubic
theorem homogeneousKernel_eq_cubic (Z W : Homogeneous) :
    homogeneousKernel Z W = homogeneousCubic (homogeneousCoefficients W) Z := by
  simp only [homogeneousKernel, homogeneousCubic, homogeneousCoefficients,
    overlap, Fin.sum_univ_succ, firstDegree, secondDegree, weights,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num
  ring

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

/-- Every cubic section obeys the appropriate transition on any coordinate
chart, so no choice of the original denominator excludes another chart. -/
-- Review role: MAIN | CompactHomogeneousReturn.section_all_charts
theorem section_all_charts (f : sectionSpace) (j : Fin 3) (Z : Homogeneous)
    (hj : Z j ≠ 0) :
    homogeneousSection f Z = (Z j) ^ 3 * homogeneousSection f (normalizeAt j Z) := by
  simp only [normalizeAt, homogeneousSection, homogeneousCubic_scale]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hj, one_pow, one_mul]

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

/-- Finite section evaluation retains every coefficient under homogeneous
transport. Labels may lie in any chart, including the original infinity line. -/
-- Review role: MAIN | CompactHomogeneousReturn.finite_homogeneous_transport
theorem finite_homogeneous_transport {ι : Type*} [Fintype ι]
    (U : Matrix (Fin 2) (Fin 2) ℂ) (c : ι → ℂ) (W : ι → Homogeneous)
    (Z : Homogeneous) :
    (∑ i, c i * homogeneousKernel (lift U.conjTranspose Z) (W i)) =
      ∑ i, c i * homogeneousKernel Z (lift U (W i)) := by
  simp only [homogeneous_section_transport]

end Drk.FPL.CompactHomogeneousReturn
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
