import YangMills.NativeRateGap

/-!
The existing weighted eigenbasis supplies trace zero on the whole excited
radial sector. Its first column is the constant mode, so the first row of
the upstream Gram identity measures exactly the weighted radial trace.
The resulting three-parameter carrier is precisely the trace-zero subspace;
its gap theorems require no separately supplied trace condition.
This identifies the finite radial sector, not a physical state space.
-/

noncomputable section
namespace YangMills.UpstreamTraceZero

open Matrix HilbertPolya.NativeRadialSymbol HilbertPolya.NativeCasimirQuadratic
open YangMills.NativeRadialGap YangMills.NativeRateGap

/-- Read the constant-mode row of the existing weighted Gram certificate. -/
theorem radialTrace_eigenbasis (a : Fin 4 → ℂ) :
    radialTrace (radialEigenvectors.mulVec a) = 10 * a 0 := by
  have hconstant (i : Fin 4) : radialEigenvectors i 0 = 1 := by
    fin_cases i <;> norm_num [radialEigenvectors]
  have hpair (v : Fin 4 → ℂ) :
      (radialEigenvectors.conjTranspose.mulVec
        ((Matrix.diagonal ![1, 2, 3, 4]).mulVec v)) 0 = radialTrace v := by
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hconstant,
      Matrix.diagonal, Fin.sum_univ_succ, radialTrace]
    ring
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => (M.mulVec a) 0)
    radial_eigen_weighted_gram
  simp only [← Matrix.mulVec_mulVec] at h
  rw [hpair] at h
  simpa [Matrix.mulVec, dotProduct, Matrix.diagonal] using h

/-- All three nonconstant columns of the original radial eigenbasis. -/
def excitedRadial (c : Fin 3 → ℂ) : Fin 4 → ℂ :=
  radialEigenvectors.mulVec ![0, c 0, c 1, c 2]

theorem excitedRadial_trace_zero (c : Fin 3 → ℂ) :
    radialTrace (excitedRadial c) = 0 := by
  rw [excitedRadial, radialTrace_eigenbasis]
  simp

/-- The existing basis is nonsingular, so no excitation coordinate is lost. -/
theorem excitedRadial_injective : Function.Injective excitedRadial := by
  have hinj : Function.Injective radialEigenvectors.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det radialEigenvectors).mpr
        (isUnit_iff_ne_zero.mpr radial_eigenvectors_det_ne_zero))
  intro c d h
  have he := hinj h
  ext i
  fin_cases i
  · exact congrFun he 1
  · exact congrFun he 2
  · exact congrFun he 3

/-- This parametrizes the entire trace-zero sector, not just selected modes. -/
theorem exists_excitedRadial_iff (v : Fin 4 → ℂ) :
    (∃ c : Fin 3 → ℂ, excitedRadial c = v) ↔ radialTrace v = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    exact excitedRadial_trace_zero c
  · intro hv
    let a := radialEigenvectors⁻¹.mulVec v
    have hva : radialEigenvectors.mulVec a = v := by
      dsimp [a]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr radial_eigenvectors_det_ne_zero),
        Matrix.one_mulVec]
    have ha : a 0 = 0 := by
      have h := radialTrace_eigenbasis a
      rw [hva, hv] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
    have hcoordinates : ![0, a 1, a 2, a 3] = a := by
      ext i
      fin_cases i <;> simp [ha]
    refine ⟨![a 1, a 2, a 3], ?_⟩
    change radialEigenvectors.mulVec ![0, a 1, a 2, a 3] = v
    rw [hcoordinates, hva]

theorem excitedRadial_half_gap (c : Fin 3 → ℂ) :
    (1 / 2 : ℝ) * rankNorm (excitedRadial c) ≤ excitationEnergy (excitedRadial c) :=
  half_excitation_gap _ (excitedRadial_trace_zero c)

theorem excitedRadial_casimir_gap (c : Fin 3 → ℂ) :
    3 * rankNorm (excitedRadial c) ≤ differenceEnergy (excitedRadial c) :=
  trace_zero_gap _ (excitedRadial_trace_zero c)

end YangMills.UpstreamTraceZero
