-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.C7Euler
import Drk.Papers.NoFreeParameters.KernelBoundaryResponse
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
Explicit infinitesimal symmetry of the CH² candidate in the signature (2,1)
matrix model. The tangent generators produce the stabilizer by commutation.
Its central element induces multiplication by i on the SAME tangent carrier.
This identifies the candidate's algebra; it does not assume or prove that an
arbitrary DRK realization has this tangent dimension.
-/

noncomputable section
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CH2LieCommutators

open Matrix

-- Review role: SUPPORT | CH2LieCommutators.Mat
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
-- Review role: SUPPORT | CH2LieCommutators.Tangent
abbrev Tangent := Fin 2 → ℂ

/-- The signature matrix used by the paper's noncompact model. -/
-- Review role: SUPPORT | CH2LieCommutators.eta
def eta : Mat := !![1, 0, 0; 0, 1, 0; 0, 0, -1]

/-- The defining infinitesimal special-unitary equations, over the reals. -/
-- Review role: SUPPORT | CH2LieCommutators.IsSu21
def IsSu21 (M : Mat) : Prop := M.conjTranspose * eta + eta * M = 0 ∧ M.trace = 0

/-- Tangent displacement at the distinguished negative line. -/
-- Review role: SUPPORT | CH2LieCommutators.X
def X (u : Tangent) : Mat :=
  !![0, 0, u 0; 0, 0, u 1; star (u 0), star (u 1), 0]

/-- The stabilizer embedding; trace zero fixes the final diagonal entry. -/
-- Review role: SUPPORT | CH2LieCommutators.H
def H (A : Matrix (Fin 2) (Fin 2) ℂ) : Mat :=
  !![A 0 0, A 0 1, 0; A 1 0, A 1 1, 0; 0, 0, -(A 0 0 + A 1 1)]

-- Review role: SUPPORT | CH2LieCommutators.X1
def X1 : Mat := X ![1, 0]
-- Review role: SUPPORT | CH2LieCommutators.Y1
def Y1 : Mat := X ![Complex.I, 0]
-- Review role: SUPPORT | CH2LieCommutators.X2
def X2 : Mat := X ![0, 1]
-- Review role: SUPPORT | CH2LieCommutators.Y2
def Y2 : Mat := X ![0, Complex.I]
-- Review role: SUPPORT | CH2LieCommutators.H1
def H1 : Mat := H !![Complex.I, 0; 0, 0]
-- Review role: SUPPORT | CH2LieCommutators.H2
def H2 : Mat := H !![0, 0; 0, Complex.I]
-- Review role: SUPPORT | CH2LieCommutators.A12
def A12 : Mat := H !![0, 1; -1, 0]
-- Review role: SUPPORT | CH2LieCommutators.B12
def B12 : Mat := H !![0, Complex.I; Complex.I, 0]

macro "ch2_matrix_calc" : tactic =>
  `(tactic| (ext i j : 2; fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, X, H, X1, Y1, X2, Y2, H1, H2, A12, B12,
      Matrix.mul_apply, Fin.sum_univ_succ, Complex.real_smul] <;> ring))

/-- Tangent commutators are calculated in the stabilizer, not postulated. -/
-- Review role: DIAGNOSTIC | CH2LieCommutators.tangent_commutator
theorem tangent_commutator (u v : Tangent) :
    ⁅X u, X v⁆ = H (fun i j => u i * star (v j) - v i * star (u j)) := by
  ch2_matrix_calc

/-- The isotropy representation includes the action on the distinguished line. -/
-- Review role: DIAGNOSTIC | CH2LieCommutators.stabilizer_tangent_commutator
theorem stabilizer_tangent_commutator (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.conjTranspose = -A) (u : Tangent) :
    ⁅H A, X u⁆ = X ((A + A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec u) := by
  have h00 := congrFun (congrFun hA 0) 0
  have h01 := congrFun (congrFun hA 0) 1
  have h10 := congrFun (congrFun hA 1) 0
  have h11 := congrFun (congrFun hA 1) 1
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h00 h01 h10 h11
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, X, H, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.trace, Matrix.diag, Matrix.one_apply, Fin.sum_univ_succ,
      h00, h01, h10, h11] <;> ring

-- Review role: DIAGNOSTIC | CH2LieCommutators.stabilizer_commutator
theorem stabilizer_commutator (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ⁅H A, H B⁆ = H ⁅A, B⁆ := by
  ch2_matrix_calc

-- Review role: SUPPORT | CH2LieCommutators.bracket_X1_Y1
theorem bracket_X1_Y1 : ⁅X1, Y1⁆ = (-2 : ℝ) • H1 := by ch2_matrix_calc
-- Review role: SUPPORT | CH2LieCommutators.bracket_X2_Y2
theorem bracket_X2_Y2 : ⁅X2, Y2⁆ = (-2 : ℝ) • H2 := by ch2_matrix_calc
-- Review role: SUPPORT | CH2LieCommutators.bracket_X1_X2
theorem bracket_X1_X2 : ⁅X1, X2⁆ = A12 := by ch2_matrix_calc
-- Review role: SUPPORT | CH2LieCommutators.bracket_Y1_Y2
theorem bracket_Y1_Y2 : ⁅Y1, Y2⁆ = A12 := by ch2_matrix_calc
-- Review role: SUPPORT | CH2LieCommutators.bracket_X1_Y2
theorem bracket_X1_Y2 : ⁅X1, Y2⁆ = -B12 := by ch2_matrix_calc
-- Review role: SUPPORT | CH2LieCommutators.bracket_Y1_X2
theorem bracket_Y1_X2 : ⁅Y1, X2⁆ = B12 := by ch2_matrix_calc

/-- General element in the eight displayed real coordinates. -/
-- Review role: SUPPORT | CH2LieCommutators.combination
def combination (r : Fin 8 → ℝ) : Mat :=
  r 0 • H1 + r 1 • H2 + r 2 • A12 + r 3 • B12 +
    r 4 • X1 + r 5 • Y1 + r 6 • X2 + r 7 • Y2

/-- Coordinates read from the matrix itself. -/
-- Review role: SUPPORT | CH2LieCommutators.coordinates
def coordinates (M : Mat) : Fin 8 → ℝ :=
  ![(M 0 0).im, (M 1 1).im, (M 0 1).re, (M 0 1).im,
    (M 0 2).re, (M 0 2).im, (M 1 2).re, (M 1 2).im]

-- Review role: SUPPORT | CH2LieCommutators.coordinates_combination
theorem coordinates_combination (r : Fin 8 → ℝ) :
    coordinates (combination r) = r := by
  funext i
  fin_cases i <;>
    simp [coordinates, combination, X1, Y1, X2, Y2, H1, H2, A12, B12, X, H]

set_option linter.unnecessarySeqFocus false in
-- Review role: SUPPORT | CH2LieCommutators.combination_isSu21
theorem combination_isSu21 (r : Fin 8 → ℝ) : IsSu21 (combination r) := by
  constructor
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [combination, X1, Y1, X2, Y2, H1, H2, A12, B12, X, H, eta,
        Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  · apply Complex.ext <;>
      simp [combination, X1, Y1, X2, Y2, H1, H2, A12, B12, X, H,
        Matrix.trace, Matrix.diag, Fin.sum_univ_succ]

/-- No special-unitary matrix is omitted by the eight real coordinates. -/
-- Review role: SUPPORT | CH2LieCommutators.combination_coordinates
theorem combination_coordinates (M : Mat) (hM : IsSu21 M) :
    combination (coordinates M) = M := by
  have he (i j : Fin 3) := congrFun (congrFun hM.1 i) j
  have hr00 := congrArg Complex.re (he 0 0)
  have hr11 := congrArg Complex.re (he 1 1)
  have hr22 := congrArg Complex.re (he 2 2)
  have hr01 := congrArg Complex.re (he 0 1)
  have hi01 := congrArg Complex.im (he 0 1)
  have hr02 := congrArg Complex.re (he 0 2)
  have hi02 := congrArg Complex.im (he 0 2)
  have hr12 := congrArg Complex.re (he 1 2)
  have hi12 := congrArg Complex.im (he 1 2)
  have hit := congrArg Complex.im hM.2
  simp [eta, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.trace, Matrix.diag,
    Fin.sum_univ_succ]
    at hr00 hr11 hr22 hr01 hi01 hr02 hi02 hr12 hi12 hit
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [combination, coordinates, X1, Y1, X2, Y2, H1, H2, A12, B12, X, H] <;>
    linarith

/-- The defining equations form a real Lie subalgebra of the matrix algebra. -/
-- Review role: SUPPORT | CH2LieCommutators.su21
def su21 : LieSubalgebra ℝ Mat where
  carrier := {M | IsSu21 M}
  zero_mem' := by simp [IsSu21]
  add_mem' := by
    intro M N hM hN
    refine ⟨?_, by simp [Matrix.trace_add, hM.2, hN.2]⟩
    calc
      (M + N).conjTranspose * eta + eta * (M + N) =
          (M.conjTranspose * eta + eta * M) +
            (N.conjTranspose * eta + eta * N) := by
              simp only [Matrix.conjTranspose_add, add_mul, mul_add]
              abel
      _ = 0 := by rw [hM.1, hN.1, add_zero]
  smul_mem' := by
    intro r M hM
    refine ⟨?_, by simp [Matrix.trace_smul, hM.2]⟩
    simpa only [Matrix.conjTranspose_smul, star_trivial, smul_mul_assoc,
      mul_smul_comm, ← smul_add, smul_zero] using congrArg (r • ·) hM.1
  lie_mem' := by
    intro M N hM hN
    refine ⟨?_, ?_⟩
    swap
    · rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm M N, sub_self]
    have hm := eq_neg_of_add_eq_zero_left hM.1
    have hn := eq_neg_of_add_eq_zero_left hN.1
    simp only [Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      sub_mul, mul_sub, mul_assoc, hm, hn, mul_neg]
    simp only [← mul_assoc, hn, hm, neg_mul, neg_neg]
    simp only [mul_assoc]
    abel

-- Review role: SUPPORT | CH2LieCommutators.tangentGenerators
def tangentGenerators : Set Mat := {X1, Y1, X2, Y2}

-- Review role: SUPPORT | CH2LieCommutators.tangentLieSpan
def tangentLieSpan : LieSubalgebra ℝ Mat :=
  LieSubalgebra.lieSpan ℝ Mat tangentGenerators

-- Review role: SUPPORT | CH2LieCommutators.tangent_generators_mem
theorem tangent_generators_mem : X1 ∈ tangentLieSpan ∧ Y1 ∈ tangentLieSpan ∧
    X2 ∈ tangentLieSpan ∧ Y2 ∈ tangentLieSpan := by
  have h := LieSubalgebra.subset_lieSpan (R := ℝ) (L := Mat) (s := tangentGenerators)
  exact ⟨h (by simp [tangentGenerators]), h (by simp [tangentGenerators]),
    h (by simp [tangentGenerators]), h (by simp [tangentGenerators])⟩

-- Review role: SUPPORT | CH2LieCommutators.stabilizer_generators_mem
theorem stabilizer_generators_mem : H1 ∈ tangentLieSpan ∧ H2 ∈ tangentLieSpan ∧
    A12 ∈ tangentLieSpan ∧ B12 ∈ tangentLieSpan := by
  obtain ⟨hx1, hy1, hx2, hy2⟩ := tangent_generators_mem
  have hh1 := tangentLieSpan.smul_mem (-1 / 2 : ℝ) (tangentLieSpan.lie_mem hx1 hy1)
  have hh2 := tangentLieSpan.smul_mem (-1 / 2 : ℝ) (tangentLieSpan.lie_mem hx2 hy2)
  rw [bracket_X1_Y1, smul_smul] at hh1
  rw [bracket_X2_Y2, smul_smul] at hh2
  norm_num at hh1 hh2
  exact ⟨hh1, hh2, bracket_X1_X2 ▸ tangentLieSpan.lie_mem hx1 hx2,
    bracket_Y1_X2 ▸ tangentLieSpan.lie_mem hy1 hx2⟩

/-- Every matrix satisfying the defining equations is in the generated Lie algebra. -/
-- Review role: SUPPORT | CH2LieCommutators.isSu21_mem_tangentLieSpan
theorem isSu21_mem_tangentLieSpan (M : Mat) (hM : IsSu21 M) :
    M ∈ tangentLieSpan := by
  rw [← combination_coordinates M hM]
  obtain ⟨hx1, hy1, hx2, hy2⟩ := tangent_generators_mem
  obtain ⟨hh1, hh2, ha, hb⟩ := stabilizer_generators_mem
  unfold combination
  exact tangentLieSpan.add_mem
    (tangentLieSpan.add_mem
      (tangentLieSpan.add_mem
        (tangentLieSpan.add_mem
          (tangentLieSpan.add_mem
            (tangentLieSpan.add_mem
              (tangentLieSpan.add_mem (tangentLieSpan.smul_mem _ hh1)
                (tangentLieSpan.smul_mem _ hh2))
              (tangentLieSpan.smul_mem _ ha)) (tangentLieSpan.smul_mem _ hb))
          (tangentLieSpan.smul_mem _ hx1)) (tangentLieSpan.smul_mem _ hy1))
      (tangentLieSpan.smul_mem _ hx2)) (tangentLieSpan.smul_mem _ hy2)

-- Review role: SUPPORT | CH2LieCommutators.tangent_isSu21
theorem tangent_isSu21 (u : Tangent) : IsSu21 (X u) := by
  constructor
  · ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp [X, eta, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [X, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]

/-- Equality with the equation-defined su(2,1), not merely closure in a chosen span. -/
-- Review role: DIAGNOSTIC | CH2LieCommutators.tangentLieSpan_eq_su21
theorem tangentLieSpan_eq_su21 : tangentLieSpan = su21 := by
  apply le_antisymm
  · apply LieSubalgebra.lieSpan_le.mpr
    intro M hM
    simp only [tangentGenerators, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl | rfl | rfl
    all_goals exact tangent_isSu21 _
  · intro M hM
    exact isSu21_mem_tangentLieSpan M hM

/-- The normal form is a linear equivalence, so it also certifies independence. -/
-- Review role: SUPPORT | CH2LieCommutators.coordinateEquiv
def coordinateEquiv : su21 ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun M := coordinates M
  invFun r := ⟨combination r, combination_isSu21 r⟩
  left_inv M := Subtype.ext (combination_coordinates M M.property)
  right_inv := coordinates_combination
  map_add' M N := by
    funext i
    fin_cases i <;> simp [coordinates]
  map_smul' r M := by
    funext i
    fin_cases i <;> simp [coordinates]

-- Review role: DIAGNOSTIC | CH2LieCommutators.su21_real_dimension
theorem su21_real_dimension : Module.finrank ℝ su21 = 8 := by
  rw [coordinateEquiv.finrank_eq]
  simp

/-- The normalized central stabilizer generator. It is not central in su(2,1). -/
-- Review role: SUPPORT | CH2LieCommutators.Z
def Z : Mat := (1 / 3 : ℝ) • (H1 + H2)

-- Review role: SUPPORT | CH2LieCommutators.Z_from_tangent_commutators
theorem Z_from_tangent_commutators :
    Z = (-1 / 6 : ℝ) • (⁅X1, Y1⁆ + ⁅X2, Y2⁆) := by
  rw [bracket_X1_Y1, bracket_X2_Y2, ← smul_add, smul_smul]
  norm_num [Z]

-- Review role: SUPPORT | CH2LieCommutators.Z_central_in_stabilizer
theorem Z_central_in_stabilizer (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ⁅Z, H A⁆ = 0 := by
  unfold Z
  ch2_matrix_calc

-- Review role: DIAGNOSTIC | CH2LieCommutators.Z_tangent_action
theorem Z_tangent_action (u : Tangent) :
    ⁅Z, X u⁆ = X (Complex.I • u) := by
  unfold Z
  ch2_matrix_calc

-- Select the standard analytic instances explicitly alongside the Lie-module instances.
local instance : NormedSpace ℝ Tangent := NormedSpace.restrictScalars ℝ ℂ Tangent
local instance : NormedRing (Tangent →L[ℝ] Tangent) := ContinuousLinearMap.toNormedRing
local instance : NormedAlgebra ℝ (Tangent →L[ℝ] Tangent) :=
  ContinuousLinearMap.toNormedAlgebra
local instance : CompleteSpace (Tangent →L[ℝ] Tangent) :=
  ContinuousLinearMap.instCompleteSpace

/-- The same tangent action, as a continuous real-linear operator. -/
-- Review role: SUPPORT | CH2LieCommutators.Q
def Q : Tangent →L[ℝ] Tangent :=
  (Complex.I • (ContinuousLinearMap.id ℂ Tangent)).restrictScalars ℝ

-- Review role: SUPPORT | CH2LieCommutators.Q_is_ad_Z
theorem Q_is_ad_Z (u : Tangent) : X (Q u) = ⁅Z, X u⁆ := by
  simpa [Q] using (Z_tangent_action u).symm

/-- Identify the central commutator with the existing canonical kernel's
geometric generator in the CH² chart, without introducing another action. -/
-- Review role: BRIDGE | CH2LieCommutators.ad_Z_eq_geometricGenerator
theorem ad_Z_eq_geometricGenerator (v : KernelBoundaryResponse.Chart 1) :
    ⁅Z, X (fun i => v i)⁆ =
      X (fun i => (KernelBoundaryResponse.geometricGenerator 1 v) i) := by
  simpa [KernelBoundaryResponse.geometricGenerator] using
    Z_tangent_action (fun i => v i)

-- Review role: DIAGNOSTIC | CH2LieCommutators.Q_square
theorem Q_square : Q * Q = (-1 : ℝ) • (1 : Tangent →L[ℝ] Tangent) := by
  ext u i
  simp [Q, smul_smul, ← mul_assoc, Complex.I_mul_I]

/-- Reuse the existing quadratic-return exponential theorem on this concrete action. -/
-- Review role: DIAGNOSTIC | CH2LieCommutators.Q_euler
theorem Q_euler (t : ℝ) :
    NormedSpace.exp (t • Q) = Real.cos t • (1 : Tangent →L[ℝ] Tangent) +
      Real.sin t • Q := by
  simpa [ConjunctiveReturn.normalized] using
    ConjunctiveReturn.exponential_formula Q (by norm_num : (0 : ℝ) < 1)
      (by simpa using Q_square) t

/-- The actual exponential agrees with the already developed geometric flow. -/
-- Review role: BRIDGE | CH2LieCommutators.Q_flow_eq_geometricFlow
theorem Q_flow_eq_geometricFlow (t : ℝ) (v : KernelBoundaryResponse.Chart 1) :
    NormedSpace.exp (t • Q) (fun i => v i) =
      fun i => (KernelBoundaryResponse.geometricFlow 1 t v) i := by
  rw [Q_euler]
  funext i
  simp [Q, KernelBoundaryResponse.geometricFlow, Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin, Complex.real_smul]
  ring

-- Review role: DIAGNOSTIC | CH2LieCommutators.Q_half_return
theorem Q_half_return : NormedSpace.exp (Real.pi • Q) = -1 := by
  rw [Q_euler]
  simp

-- Review role: DIAGNOSTIC | CH2LieCommutators.Q_full_return
theorem Q_full_return : NormedSpace.exp ((2 * Real.pi) • Q) = 1 := by
  rw [Q_euler]
  simp

end Drk.FPL.CH2LieCommutators
