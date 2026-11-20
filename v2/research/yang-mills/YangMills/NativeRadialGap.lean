import HilbertPolya.NativeCasimirQuadratic

/-!
The first Yang--Mills development extends an existing operator, carrier and
quadratic form; it does not define a new Casimir or change the kernel metric.
The upstream NativeRadialSymbol calculates C and its spectrum 0,3,8,15 on
the four degree-projection symbols of the actual ten-section cubic carrier.
NativeCasimirQuadratic supplies the rank norm and difference energy.

Here we calculate the exact remainder above 3 on the trace-zero radial
subspace. This is a finite radial coercivity theorem, not a spacetime
Hamiltonian, a full SU(3) decomposition, or a continuum Yang--Mills theorem.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace YangMills.NativeRadialGap

open HilbertPolya.NativeRadialSymbol HilbertPolya.NativeCasimirQuadratic
open Drk.FPL.CompactCubicSections
open Matrix

/-- Trace in the ranks 1,2,3,4 of the EXISTING degree projections. -/
def radialTrace (v : Fin 4 → ℂ) : ℂ := v 0 + 2 * v 1 + 3 * v 2 + 4 * v 3

/-- A linear combination of the already constructed section operators. -/
def radialOperator (v : Fin 4 → ℂ) : sectionSpace →ₗ[ℂ] sectionSpace :=
  ∑ j : Fin 4, v j • degreeProjection j

/-- Explicit coordinate matrix of that operator, using the upstream basis. -/
def coefficientMatrix (v : Fin 4 → ℂ) : Matrix (Fin 10) (Fin 10) ℂ :=
  ∑ j : Fin 4, v j • Matrix.diagonal
    (fun i => if firstDegree i + secondDegree i = j.val then 1 else 0)

theorem radialOperator_coordinates (v : Fin 4 → ℂ) (f : sectionSpace) :
    coordinateEquiv.symm (radialOperator v f) =
      (coefficientMatrix v).mulVec (coordinateEquiv.symm f) := by
  ext i
  fin_cases i <;>
    simp [radialOperator, coefficientMatrix, degreeProjection, degreeFilter,
      firstDegree, secondDegree, Fin.sum_univ_succ, Matrix.mulVec, dotProduct, Matrix.diagonal]

theorem coefficientMatrix_trace (v : Fin 4 → ℂ) :
    (coefficientMatrix v).trace = radialTrace v := by
  simp [coefficientMatrix, radialTrace, Matrix.trace, Matrix.diagonal,
    firstDegree, secondDegree, Fin.sum_univ_succ]
  ring

/-- Exact remainder identity on the native projection-rank metric. -/
theorem gap_remainder (v : Fin 4 → ℂ) :
    differenceEnergy v - 3 * rankNorm v +
      (3 / 10 : ℝ) * Complex.normSq (radialTrace v) =
    (3 / 110 : ℝ) * Complex.normSq
      (11 * v 0 - 18 * v 1 + 3 * v 2 + 4 * v 3) +
    (48 / 11 : ℝ) * Complex.normSq (v 1 - 2 * v 2 + v 3) := by
  rw [rankNorm_formula]
  simp [differenceEnergy, radialTrace, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

/-- Sharp Poincare bound after removing the constant radial mode. -/
theorem trace_zero_gap (v : Fin 4 → ℂ) (hv : radialTrace v = 0) :
    3 * rankNorm v ≤ differenceEnergy v := by
  have h := gap_remainder v
  rw [hv] at h
  simp only [Complex.normSq_zero, mul_zero, add_zero] at h
  have h₁ := Complex.normSq_nonneg (11 * v 0 - 18 * v 1 + 3 * v 2 + 4 * v 3)
  have h₂ := Complex.normSq_nonneg (v 1 - 2 * v 2 + v 3)
  linarith

/-- The lower bound on the exact quadratic form proved upstream. -/
theorem quadratic_gap (v : Fin 4 → ℂ) (hv : radialTrace v = 0) :
    3 * rankNorm v ≤ (quadratic v).re := by
  rw [quadratic_eq_differenceEnergy]
  exact trace_zero_gap v hv

theorem positive_energy (v : Fin 4 → ℂ) (hv : radialTrace v = 0)
    (hne : v ≠ 0) : 0 < differenceEnergy v := by
  have hn := rankNorm_pos v hne
  have hg := trace_zero_gap v hv
  linarith

/-- The scalar zero-mode removal is a kernel calculation, not an assumption
that removing one line removes every singlet in arbitrary representations. -/
theorem radial_kernel_iff_constant (v : Fin 4 → ℂ) :
    radialMatrix.mulVec v = 0 ↔ ∃ c : ℂ, v = fun _ => c := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h3 := congrFun h 3
    simp [radialMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h3
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i
    · rfl
    · change v 1 = v 0
      linear_combination - (1 / 6 : ℂ) * h0
    · change v 2 = v 0
      linear_combination - (1 / 4 : ℂ) * h0 - (1 / 6 : ℂ) * h1
    · change v 3 = v 0
      linear_combination - (1 / 4 : ℂ) * h0 - (1 / 6 : ℂ) * h1 + (1 / 3 : ℂ) * h3
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i <;> simp [radialMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- Weak matching already yields the same gap; no eigenbasis assumption. -/
theorem gap_of_weak_match (μ : ℂ) (v : Fin 4 → ℂ)
    (hne : v ≠ 0) (htrace : radialTrace v = 0)
    (hmatch : weakResidual μ v = 0) : μ.im = 0 ∧ 3 ≤ μ.re := by
  have hi := (real_nonnegative_of_weak_match μ v hne hmatch).1
  have hn := rankNorm_pos v hne
  have hg := trace_zero_gap v htrace
  have hr := congrArg Complex.re hmatch
  rw [weakResidual_re] at hr
  simp only [Complex.zero_re] at hr
  exact ⟨hi, by nlinarith⟩

theorem gap_of_eigenvector (μ : ℂ) (v : Fin 4 → ℂ)
    (hne : v ≠ 0) (htrace : radialTrace v = 0)
    (heigen : radialMatrix.mulVec v = μ • v) : μ.im = 0 ∧ 3 ≤ μ.re :=
  gap_of_weak_match μ v hne htrace (weak_match_of_eigenvector μ v heigen)

/-- Attainment uses the first nonconstant eigenvector already computed upstream. -/
theorem gap_attained :
    let v : Fin 4 → ℂ := fun i => radialEigenvectors i 1
    radialTrace v = 0 ∧ rankNorm v = 5 / 2 ∧ differenceEnergy v = 15 / 2 ∧
      radialMatrix.mulVec v = (3 : ℂ) • v := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [radialTrace, radialEigenvectors]
  · norm_num [rankNorm_formula, radialEigenvectors, Complex.normSq_apply]
  · norm_num [differenceEnergy, radialEigenvectors, Complex.normSq_apply]
  · ext i
    fin_cases i <;> norm_num [radialMatrix, radialEigenvectors, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]

/-- Scaling is explicit. No physical Hessian or Hamiltonian is identified here. -/
theorem scaled_gap (κ : ℝ) (hκ : 0 ≤ κ) (v : Fin 4 → ℂ)
    (hv : radialTrace v = 0) :
    (3 * κ) * rankNorm v ≤ κ * differenceEnergy v := by
  have h := mul_le_mul_of_nonneg_left (trace_zero_gap v hv) hκ
  nlinarith

/-- The old paper's coefficient gives 9/4 ON THIS RADIAL SUBSPACE, conditional
on using that scaling; the geometric/physical identification remains open. -/
theorem three_quarters_gap (v : Fin 4 → ℂ) (hv : radialTrace v = 0) :
    (9 / 4 : ℝ) * rankNorm v ≤ (3 / 4 : ℝ) * differenceEnergy v := by
  convert scaled_gap (3 / 4) (by norm_num) v hv using 1
  norm_num

end YangMills.NativeRadialGap
