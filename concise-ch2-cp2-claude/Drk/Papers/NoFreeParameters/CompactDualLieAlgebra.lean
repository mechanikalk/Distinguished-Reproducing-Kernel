import Drk.Papers.NoFreeParameters.CH2LieCommutators

/-!
Concrete compact duality of the existing three-by-three Lie matrices.

The noncompact tangent matrix is the existing `CH2LieCommutators.X u`.
Multiplication of that MATRIX by `i` gives a compact skew-adjoint tangent
matrix. Multiplication by `-i` recovers the original tangent matrix. The
stabilizer `H A` is shared, its tangent action is unchanged, and the bracket
of two tangent matrices changes sign. This is the finite matrix relation
between k + p and k + i p, not an isomorphism of their real Lie brackets.

The result is about these explicit matrix models. It does not construct
global symmetric manifolds, classify their global forms, or require one
reproductive state to carry both signed kernels.
-/

noncomputable section
namespace Drk.FPL.CompactDualLieAlgebra

open Matrix CH2LieCommutators

/-- The compact tangent matrix in the common complex matrix algebra. -/
-- Review role: SUPPORT | CompactDualLieAlgebra.Xc
def Xc (u : Tangent) : Mat := (Complex.I : ℂ) • X u

/-- The equation-defined compact special-unitary matrix condition. -/
-- Review role: SUPPORT | CompactDualLieAlgebra.IsSu3
def IsSu3 (M : Mat) : Prop := M.conjTranspose = -M ∧ M.trace = 0

/-- The noncompact tangent matrices are Hermitian in the ambient matrix algebra. -/
-- Review role: SUPPORT | CompactDualLieAlgebra.X_conjTranspose
theorem X_conjTranspose (u : Tangent) : (X u).conjTranspose = X u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Matrix.conjTranspose_apply]

/-- Compact dualization retains the zero trace of the tangent block. -/
-- Review role: BRIDGE | CompactDualLieAlgebra.Xc_trace
theorem Xc_trace (u : Tangent) : (Xc u).trace = 0 := by
  rw [Xc, Matrix.trace_smul, (tangent_isSu21 u).2, smul_zero]

/-- Multiplying the ambient tangent matrix by i changes Hermitian to skew-Hermitian. -/
-- Review role: BRIDGE | CompactDualLieAlgebra.Xc_skew
theorem Xc_skew (u : Tangent) : (Xc u).conjTranspose = -Xc u := by
  simp [Xc, Matrix.conjTranspose_smul, X_conjTranspose]

/-- Every dual tangent matrix satisfies the compact special-unitary equations. -/
-- Review role: MAIN | CompactDualLieAlgebra.Xc_isSu3
theorem Xc_isSu3 (u : Tangent) : IsSu3 (Xc u) :=
  ⟨Xc_skew u, Xc_trace u⟩

/-- The inverse dualization uses minus i, with no loss of tangent information. -/
-- Review role: MAIN | CompactDualLieAlgebra.Xc_inverse
theorem Xc_inverse (u : Tangent) : (-Complex.I : ℂ) • Xc u = X u := by
  simp [Xc, smul_smul]

/-- The recovered matrix belongs to the existing noncompact Lie algebra. -/
-- Review role: BRIDGE | CompactDualLieAlgebra.inverse_isSu21
theorem inverse_isSu21 (u : Tangent) : IsSu21 ((-Complex.I : ℂ) • Xc u) := by
  rw [Xc_inverse]
  exact tangent_isSu21 u

/-- The shared stabilizer is traceless for every upper block. -/
-- Review role: SUPPORT | CompactDualLieAlgebra.H_trace
theorem H_trace (A : Matrix (Fin 2) (Fin 2) ℂ) : (H A).trace = 0 := by
  simp [H, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]

/-- A skew-Hermitian upper block gives the same skew-Hermitian stabilizer. -/
-- Review role: BRIDGE | CompactDualLieAlgebra.H_skew
theorem H_skew (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.conjTranspose = -A) : (H A).conjTranspose = -H A := by
  have h00 := congrFun (congrFun hA 0) 0
  have h01 := congrFun (congrFun hA 0) 1
  have h10 := congrFun (congrFun hA 1) 0
  have h11 := congrFun (congrFun hA 1) 1
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, Matrix.conjTranspose_apply, h00, h01, h10, h11, add_comm]

/-- The same stabilizer satisfies the noncompact signature equations. -/
-- Review role: BRIDGE | CompactDualLieAlgebra.H_isSu21
theorem H_isSu21 (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.conjTranspose = -A) : IsSu21 (H A) := by
  refine ⟨?_, H_trace A⟩
  rw [H_skew A hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, eta]

/-- The compact and noncompact models share this entire u(2) stabilizer. -/
-- Review role: MAIN | CompactDualLieAlgebra.H_shared
theorem H_shared (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.conjTranspose = -A) : IsSu3 (H A) ∧ IsSu21 (H A) :=
  ⟨⟨H_skew A hA, H_trace A⟩, H_isSu21 A hA⟩

/-- The tangent bracket reverses sign under compact dualization. -/
-- Review role: MAIN | CompactDualLieAlgebra.tangent_commutator_sign
theorem tangent_commutator_sign (u v : Tangent) :
    ⁅Xc u, Xc v⁆ = -⁅X u, X v⁆ := by
  simp only [Xc, smul_lie, lie_smul, smul_smul, Complex.I_mul_I, neg_one_smul]

/-- The existing calculated stabilizer bracket supplies the compact bracket as well. -/
-- Review role: BRIDGE | CompactDualLieAlgebra.tangent_commutator
theorem tangent_commutator (u v : Tangent) :
    ⁅Xc u, Xc v⁆ = -H (fun i j => u i * star (v j) - v i * star (u j)) := by
  rw [tangent_commutator_sign, CH2LieCommutators.tangent_commutator]

/-- The shared isotropy acts on the compact tangent labels by the same full operator. -/
-- Review role: MAIN | CompactDualLieAlgebra.stabilizer_tangent_commutator
theorem stabilizer_tangent_commutator (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.conjTranspose = -A) (u : Tangent) :
    ⁅H A, Xc u⁆ = Xc ((A + A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec u) := by
  simp only [Xc, lie_smul, CH2LieCommutators.stabilizer_tangent_commutator A hA]

/-- The stabilizer block is closed under its shared bracket. -/
-- Review role: BRIDGE | CompactDualLieAlgebra.stabilizer_commutator
theorem stabilizer_commutator (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ⁅H A, H B⁆ = H ⁅A, B⁆ :=
  CH2LieCommutators.stabilizer_commutator A B

/-- Every compact block sum satisfies the compact special-unitary equations. -/
-- Review role: BRIDGE | CompactDualLieAlgebra.compact_sum_isSu3
theorem compact_sum_isSu3 (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.conjTranspose = -A) (u : Tangent) : IsSu3 (H A + Xc u) := by
  constructor
  · rw [Matrix.conjTranspose_add, H_skew A hA, Xc_skew, neg_add]
  · rw [Matrix.trace_add, H_trace, Xc_trace, add_zero]

/-- The compact model is exactly the shared stabilizer plus the dual tangent block. -/
-- Review role: MAIN | CompactDualLieAlgebra.compact_decomposition
theorem compact_decomposition (M : Mat) (hM : IsSu3 M) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      A.conjTranspose = -A ∧ ∃ u : Tangent, M = H A + Xc u := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := fun i j => M i.castSucc j.castSucc
  let u : Tangent := fun i => -Complex.I * M i.castSucc 2
  have hA : A.conjTranspose = -A := by
    ext i j
    simpa [A, Matrix.conjTranspose_apply] using
      congrFun (congrFun hM.1 i.castSucc) j.castSucc
  refine ⟨A, hA, u, ?_⟩
  have h20 := congrFun (congrFun hM.1 2) 0
  have h21 := congrFun (congrFun hM.1 2) 1
  have hr20 := congrArg Complex.re h20
  have hi20 := congrArg Complex.im h20
  have hr21 := congrArg Complex.re h21
  have hi21 := congrArg Complex.im h21
  have hrt := congrArg Complex.re hM.2
  have hit := congrArg Complex.im hM.2
  simp [Matrix.conjTranspose_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]
    at hr20 hi20 hr21 hi21 hrt hit
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [A, u, H, Xc, X] <;> linarith

end Drk.FPL.CompactDualLieAlgebra
