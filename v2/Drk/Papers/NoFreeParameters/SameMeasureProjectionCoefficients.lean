import Drk.Papers.NoFreeParameters.QuaternionicCompactSpectralGap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Matrix.Mul

/-!
Finite orthogonal kernel sectors under ONE measure. The kernels are matrices
over the reals, with every value-coordinate retained in their contraction;
value dimension four is allowed without choosing a complex scalar line.

Mutual integral reproduction and a nonzero readout in each sector derive
linear independence operationally: convolution with a sector isolates its
coefficient. Exact reproduction of their finite linear combination therefore
forces each coefficient to be zero or one. These are consequences of the
same measure identities, not assumed projection weights. The existence,
completeness, orthogonality, and multiplicity of such a sector decomposition
for a geometric candidate remain separate construction obligations.
-/

noncomputable section
namespace Drk.FPL.SameMeasureProjectionCoefficients

open MeasureTheory
open scoped BigOperators

variable {X ι V : Type*} [MeasurableSpace X] [DecidableEq ι] [Fintype V]

-- Review role: SUPPORT | SameMeasureProjectionCoefficients.Kernel
abbrev Kernel (X V : Type*) := X → X → Matrix V V ℝ

-- Review role: SUPPORT | SameMeasureProjectionCoefficients.convolution
def convolution (μ : Measure X) (K L : Kernel X V) : Kernel X V :=
  fun x y i j => ∫ z, (K x z * L z y) i j ∂μ

-- Review role: SUPPORT | SameMeasureProjectionCoefficients.combination
def combination (S : Finset ι) (P : ι → Kernel X V) (a : ι → ℝ) : Kernel X V :=
  fun x y => ∑ k ∈ S, a k • P k x y

section Orthogonal

variable (μ : Measure X) (S : Finset ι) (P : ι → Kernel X V)
variable (hInt : ∀ k ∈ S, ∀ l ∈ S, ∀ x y i j,
  Integrable (fun z => (P k x z * P l z y) i j) μ)
variable (hOrth : ∀ k ∈ S, ∀ l ∈ S,
  convolution μ (P k) (P l) = if k = l then P k else 0)
include hInt hOrth

/-- Literal finite convolution multiplies the coefficients, because all
cross-sector products integrate to zero under the same measure. -/
-- Review role: MAIN | SameMeasureProjectionCoefficients.convolution_combinations
theorem convolution_combinations (a b : ι → ℝ) :
    convolution μ (combination S P a) (combination S P b) =
      combination S P (fun k => a k * b k) := by
  ext x y i j
  have hp (z : X) :
      (combination S P a x z * combination S P b z y) i j =
        ∑ k ∈ S, ∑ l ∈ S, (a k * b l) * (P k x z * P l z y) i j := by
    simp only [combination, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    ring
  change (∫ z, (combination S P a x z * combination S P b z y) i j ∂μ) = _
  simp_rw [hp]
  rw [integral_finset_sum S (fun k hk => integrable_finset_sum S
    (fun l hl => (hInt k hk l hl x y i j).const_mul _))]
  have hv (k : ι) (hk : k ∈ S) (l : ι) (hl : l ∈ S) :
      (∫ z, (P k x z * P l z y) i j ∂μ) =
        if k = l then P k x y i j else 0 := by
    have h := congrArg (fun K : Kernel X V => K x y i j) (hOrth k hk l hl)
    by_cases hkl : k = l <;> simpa [convolution, hkl] using h
  simp only [combination, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_finset_sum S (fun l hl => (hInt k hk l hl x y i j).const_mul _)]
  simp_rw [integral_const_mul]
  have hsum : (∑ l ∈ S, (a k * b l) * (∫ z, (P k x z * P l z y) i j ∂μ)) =
      ∑ l ∈ S, (a k * b l) * (if k = l then P k x y i j else 0) := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [hv k hk l hl]
  rw [hsum]
  simp [hk]

/-- Convolution by one genuine sector extracts its coefficient. No separate
linear-independence premise is required. -/
-- Review role: BRIDGE | SameMeasureProjectionCoefficients.convolution_sector_combination
theorem convolution_sector_combination (a : ι → ℝ) (k : ι) (hk : k ∈ S) :
    convolution μ (P k) (combination S P a) = a k • P k := by
  have hp : combination S P (fun l => if l = k then 1 else 0) = P k := by
    ext x y i j
    simp [combination, hk]
  rw [← hp]
  rw [convolution_combinations μ S P hInt hOrth]
  ext x y i j
  simp [combination, hk]

variable (hNonzero : ∀ k ∈ S, ∃ x y i j, P k x y i j ≠ 0)
include hNonzero

/-- Exact reproduction derives coefficient idempotence from actual integral
contractions, rather than assuming spectral projection weights. -/
-- Review role: MAIN | SameMeasureProjectionCoefficients.coefficients_idempotent
theorem coefficients_idempotent (a : ι → ℝ)
    (hrep : convolution μ (combination S P a) (combination S P a) = combination S P a) :
    ∀ k ∈ S, a k ^ 2 = a k := by
  have hquad : combination S P (fun k => a k * a k) = combination S P a :=
    (convolution_combinations μ S P hInt hOrth a a).symm.trans hrep
  intro k hk
  obtain ⟨x, y, i, j, hn⟩ := hNonzero k hk
  have h := congrArg (fun K => convolution μ (P k) K x y i j) hquad
  change convolution μ (P k) (combination S P (fun k => a k * a k)) x y i j =
    convolution μ (P k) (combination S P a) x y i j at h
  rw [convolution_sector_combination μ S P hInt hOrth _ k hk,
    convolution_sector_combination μ S P hInt hOrth _ k hk] at h
  change (a k * a k) * P k x y i j = a k * P k x y i j at h
  simpa only [pow_two] using mul_right_cancel₀ hn h

-- Review role: MAIN | SameMeasureProjectionCoefficients.coefficients_zero_or_one
theorem coefficients_zero_or_one (a : ι → ℝ)
    (hrep : convolution μ (combination S P a) (combination S P a) = combination S P a) :
    ∀ k ∈ S, a k = 0 ∨ a k = 1 := by
  intro k hk
  have h := coefficients_idempotent μ S P hInt hOrth hNonzero a hrep k hk
  have hf : a k * (a k - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with h0 | h1
  · exact Or.inl h0
  · right; linarith

/-- Reproduction selects an unweighted subset of the original sectors. -/
-- Review role: MAIN | SameMeasureProjectionCoefficients.reproduction_selects_sum
theorem reproduction_selects_sum (a : ι → ℝ)
    (hrep : convolution μ (combination S P a) (combination S P a) = combination S P a) :
    combination S P a = fun x y => ∑ k ∈ S.filter (fun k => a k = 1), P k x y := by
  have h01 := coefficients_zero_or_one μ S P hInt hOrth hNonzero a hrep
  ext x y i j
  simp only [combination, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  rcases h01 k hk with h | h <;> simp [h]

/-- A nonzero reproduced kernel selects at least one sector. -/
-- Review role: BRIDGE | SameMeasureProjectionCoefficients.selected_nonempty
theorem selected_nonempty (a : ι → ℝ)
    (hrep : convolution μ (combination S P a) (combination S P a) = combination S P a)
    (hK : combination S P a ≠ 0) :
    (S.filter (fun k => a k = 1)).Nonempty := by
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  have hs := reproduction_selects_sum μ S P hInt hOrth hNonzero a hrep
  rw [he] at hs
  apply hK
  simpa using hs

end Orthogonal

/-- For the displayed compact spectral data, the actual integral identities
remove arbitrary scalar sector weights before the finite arithmetic test.
The spectral data and complete finite decomposition themselves remain inputs. -/
-- Review role: MAIN | SameMeasureProjectionCoefficients.spectral_average_ne_three
theorem spectral_average_ne_three
    (μ : Measure X) (S : Finset ℕ) (P : ℕ → Kernel X V)
    (hInt : ∀ k ∈ S, ∀ l ∈ S, ∀ x y i j,
      Integrable (fun z => (P k x z * P l z y) i j) μ)
    (hOrth : ∀ k ∈ S, ∀ l ∈ S,
      convolution μ (P k) (P l) = if k = l then P k else 0)
    (hNonzero : ∀ k ∈ S, ∃ x y i j, P k x y i j ≠ 0)
    (a : ℕ → ℝ)
    (hrep : convolution μ (combination S P a) (combination S P a) = combination S P a)
    (hK : combination S P a ≠ 0) :
    (∑ k ∈ S, a k * QuaternionicCompactSpectralGap.sectorDimension k *
      QuaternionicCompactSpectralGap.sectorEnergy k) /
      (∑ k ∈ S, a k * QuaternionicCompactSpectralGap.sectorDimension k) ≠ 3 := by
  have h01 := coefficients_zero_or_one μ S P hInt hOrth hNonzero a hrep
  have hT := selected_nonempty μ S P hInt hOrth hNonzero a hrep hK
  have hweight (f : ℕ → ℝ) : (∑ k ∈ S, a k * f k) =
      ∑ k ∈ S.filter (fun k => a k = 1), f k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    rcases h01 k hk with h | h <;> simp [h]
  simp_rw [mul_assoc]
  rw [hweight, hweight]
  exact QuaternionicCompactSpectralGap.weighted_average_ne_three _ hT

end Drk.FPL.SameMeasureProjectionCoefficients
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
