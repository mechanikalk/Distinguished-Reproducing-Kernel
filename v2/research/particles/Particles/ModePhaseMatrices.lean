import Particles.ModePhaseGeometry

/-! Concrete three phase seeds in the existing carrier endomorphisms. Their
phases and conjugacies are exact finite matrix calculations. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ModePhaseMatrices
open Particles.UnitaryTools

abbrev Mat := Matrix CarrierIndex CarrierIndex ℂ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

def reindex : Mat3 ≃ₐ[ℂ] Mat :=
  Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : CarrierIndex ≃ Fin 3).symm

theorem reindex_adjoint (M : Mat3) :
    reindex M.conjTranspose = (reindex M).conjTranspose := rfl

def special (M : Mat3) (hU : M.conjTranspose * M = 1) (hD : M.det = 1) : SU CarrierIndex :=
  ⟨⟨reindex M, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (reindex M).conjTranspose * reindex M = 1
    rw [← reindex_adjoint, ← map_mul, hU, map_one]⟩, by
      apply Circle.ext
      change (reindex M).det = 1
      rw [reindex, Matrix.det_reindexAlgEquiv]
      exact hD⟩

private def a : ℂ := (1 + Complex.I) / 2
def eigenMatrix : Mat3 := !![a, a, 0; Complex.I*a, -Complex.I*a, 0; 0, 0, 1]

private theorem eigen_unitary : eigenMatrix.conjTranspose * eigenMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [eigenMatrix, a, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.one_apply, map_ofNat, Matrix.vecMul, dotProduct, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private theorem eigen_det : eigenMatrix.det = 1 := by
  norm_num [eigenMatrix, a, Matrix.det_fin_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Complex.ext_iff,
    Complex.mul_re, Complex.mul_im]

def eigenbasis : SU CarrierIndex := special eigenMatrix eigen_unitary eigen_det

def permutationMatrix : Fin 3 → Mat3 :=
  ![1, !![1,0,0; 0,0,-1; 0,1,0], !![0,0,1; 1,0,0; 0,1,0]]

private theorem permutation_unitary (k : Fin 3) :
    (permutationMatrix k).conjTranspose * permutationMatrix k = 1 := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [permutationMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.one_apply, map_ofNat, Matrix.vecMul, dotProduct]

private theorem permutation_det (k : Fin 3) : (permutationMatrix k).det = 1 := by
  fin_cases k <;> norm_num [permutationMatrix, Matrix.det_fin_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

def permutation (k : Fin 3) : SU CarrierIndex :=
  special (permutationMatrix k) (permutation_unitary k) (permutation_det k)

def unitSeed : Mat3 := !![0,1,0; 0,0,0; 0,0,0]

theorem reindex_unitSeed : reindex unitSeed =
    Matrix.single (.inl (0 : Fin 2)) (.inl (1 : Fin 2)) (1 : ℂ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [reindex, unitSeed, Matrix.reindex_apply, finSumFinEquiv, Fin.castAdd, Fin.natAdd, Fin.castLE,
      Matrix.single, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> first | rfl | decide

/-- The first root vector in the actual quarter-turn eigenbasis. -/
def X0 : Mat := eigenbasis.val.val * reindex unitSeed * eigenbasis.val.val.conjTranspose

def UPhase (k : Fin 3) : SU CarrierIndex := eigenbasis * permutation k * eigenbasis⁻¹

/-- Conjugates of one common seed, with phases ordered as -1, i, -i. -/
def XPhase (k : Fin 3) : Mat :=
  (UPhase k).val.val * X0 * (UPhase k).val.val.conjTranspose

def phase : Fin 3 → ℂ := ![-1, Complex.I, -Complex.I]

theorem conjugacy (k : Fin 3) :
    XPhase k = (UPhase k).val.val * X0 * (UPhase k).val.val.conjTranspose := rfl

private def quarterMatrix : Mat3 := !![0,1,0; -1,0,0; 0,0,1]

theorem q_matrix : ModePhaseGeometry.q.val = reindex quarterMatrix := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [ModePhaseGeometry.q, ModePhaseGeometry.J, SharedCarrierFrame.carrier,
      Drk.FPL.IntrinsicDeterminantLine.carrier, reindex, quarterMatrix,
      Matrix.reindex_apply, finSumFinEquiv, Fin.castAdd, Fin.natAdd, Fin.castLE, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private def seedMatrix (k : Fin 3) : Mat3 :=
  eigenMatrix * permutationMatrix k * unitSeed *
    (permutationMatrix k).conjTranspose * eigenMatrix.conjTranspose

theorem XPhase_matrix (k : Fin 3) : XPhase k = reindex (seedMatrix k) := by
  unfold XPhase X0 UPhase
  change ((eigenbasis.val.val * (permutation k).val.val) * eigenbasis.val.val.conjTranspose) *
    (eigenbasis.val.val * reindex unitSeed * eigenbasis.val.val.conjTranspose) *
    (((eigenbasis.val.val * (permutation k).val.val) * eigenbasis.val.val.conjTranspose).conjTranspose) = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [mul_assoc]
  rw [← mul_assoc eigenbasis.val.val.conjTranspose eigenbasis.val.val,
    show eigenbasis.val.val.conjTranspose * eigenbasis.val.val = 1 from eigenbasis.val.property.1,
    one_mul]
  rw [← mul_assoc eigenbasis.val.val.conjTranspose eigenbasis.val.val,
    show eigenbasis.val.val.conjTranspose * eigenbasis.val.val = 1 from eigenbasis.val.property.1,
    one_mul]
  simp only [← mul_assoc]
  change reindex eigenMatrix * reindex (permutationMatrix k) * reindex unitSeed *
    (reindex (permutationMatrix k)).conjTranspose * (reindex eigenMatrix).conjTranspose = _
  simp only [← reindex_adjoint, ← map_mul, seedMatrix]

set_option maxHeartbeats 4000000 in
private theorem seed_phase (k : Fin 3) :
    quarterMatrix * seedMatrix k * quarterMatrix.conjTranspose = phase k • seedMatrix k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [quarterMatrix, seedMatrix, eigenMatrix, permutationMatrix, unitSeed, phase, a,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.one_apply, map_ofNat, Matrix.vecMul, dotProduct,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im]

/-- Each phase is derived from the actual full-frame successor, using no new spectral premise. -/
theorem eigenphase (k : Fin 3) :
    ModePhaseGeometry.q.val * XPhase k * ModePhaseGeometry.q.val.conjTranspose =
      phase k • XPhase k := by
  rw [q_matrix, XPhase_matrix, ← reindex_adjoint, ← map_mul, ← map_mul, seed_phase]
  exact map_smul reindex (phase k) (seedMatrix k)

theorem phase_distinct : Function.Injective phase := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [phase, Complex.ext_iff] at h)

theorem phase_nontrivial (k : Fin 3) : phase k ≠ 1 := by
  fin_cases k <;> norm_num [phase, Complex.ext_iff]

theorem phase_fourth (k : Fin 3) : phase k ^ 4 = 1 := by
  fin_cases k <;> norm_num [phase, pow_succ, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem X0_ne_zero : X0 ≠ 0 := by
  intro h
  have hc := congrArg (fun M : Mat => eigenbasis.val.val.conjTranspose * M * eigenbasis.val.val) h
  have hU : eigenbasis.val.val.conjTranspose * eigenbasis.val.val = 1 := eigenbasis.val.property.1
  simp only [X0, Matrix.mul_zero, Matrix.zero_mul] at hc
  simp only [← mul_assoc] at hc
  rw [hU, one_mul] at hc
  rw [mul_assoc, hU, mul_one] at hc
  have hz : unitSeed = 0 := reindex.injective (hc.trans (map_zero reindex).symm)
  have h01 := congrFun (congrFun hz 0) 1
  norm_num [unitSeed] at h01

end Particles.ModePhaseMatrices
