import Drk.Papers.NoFreeParameters.KernelSectionTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite projective transport of the same signed compact-dual kernels. A matrix
acts on the homogeneous carrier n ⊕ Fin 1; its affine denominator determines
the line multiplier. Both the kernel and section formulas are calculated from
preservation of the carrier Hermitian form, in arbitrary finite dimension.

The noncompact form used here is diag(-I,1), the negative of the usual
diag(I,-1); their preserving matrices coincide. Chart denominators must be
nonzero. For the geometric noncompact realization the input points also lie
in the ball; the algebraic identity below needs only the chart conditions.
No equality of compact and noncompact manifolds, full section spaces, or DRK
whole-state actions is declared. Multipliers express a line-bundle change of
frame; they do not rescale a returned kernel to repair reproduction.
-/

noncomputable section
namespace Drk.FPL.ProjectiveKernelTransport

open KernelJetCarrier

variable {n : Type*} [Fintype n]

/-- The common homogeneous carrier, with its distinguished final line. -/
-- Review role: SUPPORT | ProjectiveKernelTransport.Carrier
abbrev Carrier (n : Type*) := (n ⊕ Fin 1) → ℂ

/-- The affine representative (z,1). -/
-- Review role: SUPPORT | ProjectiveKernelTransport.embed
def embed (z : n → ℂ) : Carrier n := Sum.elim z (fun _ => 1)

/-- Signed carrier form, linear in the first argument. -/
-- Review role: SUPPORT | ProjectiveKernelTransport.carrierForm
def carrierForm (compact : Bool) (x y : Carrier n) : ℂ :=
  if compact then
    x (Sum.inr 0) * star (y (Sum.inr 0)) +
      overlap (fun i => x (Sum.inl i)) (fun i => y (Sum.inl i))
  else
    x (Sum.inr 0) * star (y (Sum.inr 0)) -
      overlap (fun i => x (Sum.inl i)) (fun i => y (Sum.inl i))

/-- Preservation concerns the SAME matrix acting on the complete carrier. -/
-- Review role: SUPPORT | ProjectiveKernelTransport.PreservesForm
def PreservesForm (compact : Bool) (g : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ) : Prop :=
  ∀ x y, carrierForm compact (g.mulVec x) (g.mulVec y) = carrierForm compact x y

/-- The affine denominator produced by the homogeneous action. -/
-- Review role: SUPPORT | ProjectiveKernelTransport.denominator
def denominator (g : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ) (z : n → ℂ) : ℂ :=
  (g.mulVec (embed z)) (Sum.inr 0)

/-- The affine projective action, on its nonzero-denominator chart. -/
-- Review role: SUPPORT | ProjectiveKernelTransport.projective
def projective (g : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ) (z : n → ℂ) : n → ℂ :=
  fun i => (g.mulVec (embed z)) (Sum.inl i) / denominator g z

/-- The signed affine expression before taking the determinant degree. -/
-- Review role: SUPPORT | ProjectiveKernelTransport.base
def base (compact : Bool) (z w : n → ℂ) : ℂ :=
  if compact then 1 + overlap z w else 1 - overlap z w

private theorem overlap_complex_smul (a b : ℂ) (x y : n → ℂ) :
    overlap (fun i => a * x i) (fun i => b * y i) = (a * star b) * overlap x y := by
  simp only [overlap, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem carrierForm_smul (compact : Bool) (a b : ℂ) (x y : Carrier n) :
    carrierForm compact (a • x) (b • y) =
      (a * star b) * carrierForm compact x y := by
  have ho := overlap_complex_smul a b (fun i => x (Sum.inl i))
    (fun i => y (Sum.inl i))
  cases compact <;>
    simp only [carrierForm, Bool.false_eq_true, ↓reduceIte, Pi.smul_apply,
      smul_eq_mul, star_mul] at * <;> rw [ho] <;> ring

private theorem carrierForm_embed (compact : Bool) (z w : n → ℂ) :
    carrierForm compact (embed z) (embed w) = base compact z w := by
  cases compact <;> simp [carrierForm, embed, base]

/-- Affine coordinates reconstruct the actual homogeneous output, including its scale. -/
-- Review role: BRIDGE | ProjectiveKernelTransport.homogeneous_output
theorem homogeneous_output (g : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ) (z : n → ℂ)
    (hz : denominator g z ≠ 0) :
    g.mulVec (embed z) = denominator g z • embed (projective g z) := by
  funext i
  cases i with
  | inl i =>
      simp only [Pi.smul_apply, smul_eq_mul, embed, Sum.elim_inl, projective]
      field_simp
  | inr i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp [embed, denominator]

/-- The denominator law follows from the preserved homogeneous Hermitian form. -/
-- Review role: BRIDGE | ProjectiveKernelTransport.base_transform
theorem base_transform (compact : Bool)
    (g : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ) (hg : PreservesForm compact g)
    (z w : n → ℂ) (hz : denominator g z ≠ 0) (hw : denominator g w ≠ 0) :
    base compact (projective g z) (projective g w) =
      base compact z w / (denominator g z * star (denominator g w)) := by
  have h := hg (embed z) (embed w)
  rw [homogeneous_output g z hz, homogeneous_output g w hw,
    carrierForm_smul, carrierForm_embed, carrierForm_embed] at h
  apply (eq_div_iff (mul_ne_zero hz (star_ne_zero.mpr hw))).mpr
  simpa only [mul_comm] using h

/-- The forced kernel-coordinate factor on a single endpoint. -/
-- Review role: SUPPORT | ProjectiveKernelTransport.chartFactor
def chartFactor (compact : Bool) (p : ℕ) (d : ℂ) : ℂ :=
  if compact then (d ^ p)⁻¹ else d ^ p

/-- The inverse factor is the actual section pullback multiplier. -/
-- Review role: SUPPORT | ProjectiveKernelTransport.sectionMultiplier
def sectionMultiplier (compact : Bool) (p : ℕ) (d : ℂ) : ℂ :=
  if compact then d ^ p else (d ^ p)⁻¹

private theorem kernel_base (compact : Bool) (p : ℕ) (z w : n → ℂ) :
    kernel compact p z w =
      if compact then base compact z w ^ p else (base compact z w ^ p)⁻¹ := by
  cases compact <;> rfl

/-- Full finite signed-kernel transport, including the endpoint line factors. -/
-- Review role: BRIDGE | ProjectiveKernelTransport.kernel_transform
theorem kernel_transform (compact : Bool) (p : ℕ)
    (g : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ) (hg : PreservesForm compact g)
    (z w : n → ℂ) (hz : denominator g z ≠ 0) (hw : denominator g w ≠ 0) :
    kernel compact p (projective g z) (projective g w) =
      chartFactor compact p (denominator g z) * star (chartFactor compact p (denominator g w)) *
        kernel compact p z w := by
  rw [kernel_base, base_transform compact g hg z w hz hw, kernel_base]
  cases compact <;>
    simp only [chartFactor, Bool.false_eq_true, ↓reduceIte, div_eq_mul_inv,
      mul_pow, star_inv₀, star_pow, mul_inv_rev, inv_inv, inv_pow]
  ring

private theorem multiplier_factor (compact : Bool) (p : ℕ) (d : ℂ) (hd : d ≠ 0) :
    sectionMultiplier compact p d * chartFactor compact p d = 1 := by
  cases compact <;> simp [sectionMultiplier, chartFactor, pow_ne_zero p hd]

/-- The intrinsic kernel contraction is unchanged when its bundle factors are retained. -/
-- Review role: BRIDGE | ProjectiveKernelTransport.kernel_covariance
theorem kernel_covariance (compact : Bool) (p : ℕ)
    (g : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ) (hg : PreservesForm compact g)
    (z w : n → ℂ) (hz : denominator g z ≠ 0) (hw : denominator g w ≠ 0) :
    sectionMultiplier compact p (denominator g z) *
        star (sectionMultiplier compact p (denominator g w)) *
        kernel compact p (projective g z) (projective g w) = kernel compact p z w := by
  rw [kernel_transform compact p g hg z w hz hw]
  have hzw := multiplier_factor compact p (denominator g z) hz
  have hww := congrArg star (multiplier_factor compact p (denominator g w) hw)
  simp only [star_mul, star_one] at hww
  rw [mul_comm] at hww
  calc
    _ = (sectionMultiplier compact p (denominator g z) * chartFactor compact p (denominator g z)) *
        (star (sectionMultiplier compact p (denominator g w)) *
          star (chartFactor compact p (denominator g w))) * kernel compact p z w := by ring
    _ = kernel compact p z w := by rw [hzw, hww]; simp


end Drk.FPL.ProjectiveKernelTransport
