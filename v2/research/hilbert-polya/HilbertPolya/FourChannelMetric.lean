import HilbertPolya.FourChannelReturn

/-!
The exact metric requirement for the four-channel return matrix. Reciprocal
open-channel factors close the four-cycle, while preservation of the standard
Hermitian metric additionally fixes their conjugate relation. The counterexample
at the end distinguishes these two matrix identities. The entries remain
arbitrary scalars; no frequency-dependent realization is assigned here.
-/
noncomputable section
namespace HilbertPolya.FourChannelMetric

open Matrix HilbertPolya.FourChannelReturn

theorem cycleMatrix_gram (c d : ℂ) :
    (cycleMatrix c d).conjTranspose * cycleMatrix c d =
      diagonal ![star d * d, 1, star c * c, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycleMatrix, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.conjTranspose_apply, Matrix.diagonal]

theorem cycleMatrix_metric_defect (c d : ℂ) :
    (cycleMatrix c d).conjTranspose * cycleMatrix c d - 1 =
      diagonal ![star d * d - 1, 0, star c * c - 1, 0] := by
  rw [cycleMatrix_gram]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

theorem cycleMatrix_metric_iff (c d : ℂ) :
    (cycleMatrix c d).conjTranspose * cycleMatrix c d = 1 ↔
      star c * c = 1 ∧ star d * d = 1 := by
  rw [cycleMatrix_gram]
  constructor
  · intro h
    exact ⟨congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 2 2) h,
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h⟩
  · rintro ⟨hc, hd⟩
    rw [hc, hd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

theorem conjugate_of_reciprocal_unit (c d : ℂ)
    (hcd : c*d = 1) (hc : star c * c = 1) : d = star c := by
  calc
    d = (star c * c) * d := by rw [hc, one_mul]
    _ = star c * (c*d) := by ring
    _ = star c := by rw [hcd, mul_one]

theorem reciprocal_metric_iff_conjugate (c d : ℂ) (hcd : c*d = 1) :
    (cycleMatrix c d).conjTranspose * cycleMatrix c d = 1 ↔ d = star c := by
  constructor
  · intro h
    exact conjugate_of_reciprocal_unit c d hcd ((cycleMatrix_metric_iff c d).1 h).1
  · intro hd
    exact (cycleMatrix_unitary c d hcd hd).1

theorem reciprocal_metric_iff_unit (c d : ℂ) (hcd : c*d = 1) :
    (cycleMatrix c d).conjTranspose * cycleMatrix c d = 1 ↔ star c * c = 1 := by
  constructor
  · intro h
    exact ((cycleMatrix_metric_iff c d).1 h).1
  · intro hc
    exact (reciprocal_metric_iff_conjugate c d hcd).2
      (conjugate_of_reciprocal_unit c d hcd hc)

theorem reciprocal_metric_iff_normSq (c d : ℂ) (hcd : c*d = 1) :
    (cycleMatrix c d).conjTranspose * cycleMatrix c d = 1 ↔ Complex.normSq c = 1 := by
  rw [reciprocal_metric_iff_unit c d hcd]
  change (starRingEnd ℂ) c * c = 1 ↔ Complex.normSq c = 1
  rw [← Complex.normSq_eq_conj_mul_self]
  norm_cast

theorem cycleMatrix_fourth_iff (c d : ℂ) : cycleMatrix c d ^ 4 = 1 ↔ c*d = 1 := by
  constructor
  · intro h
    rw [cycleMatrix_fourth] at h
    have hc := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h
    simpa using hc
  · exact cycleMatrix_fourth_eq_one c d

/-- The joint four-cycle and metric requirements on this same matrix. -/
theorem return_and_metric_iff (c d : ℂ) :
    (cycleMatrix c d ^ 4 = 1 ∧
      (cycleMatrix c d).conjTranspose * cycleMatrix c d = 1) ↔
      c*d = 1 ∧ d = star c := by
  constructor
  · rintro ⟨hR, hM⟩
    have hcd := (cycleMatrix_fourth_iff c d).1 hR
    exact ⟨hcd, (reciprocal_metric_iff_conjugate c d hcd).1 hM⟩
  · rintro ⟨hcd, hd⟩
    exact ⟨cycleMatrix_fourth_eq_one c d hcd, (cycleMatrix_unitary c d hcd hd).1⟩

/-- Reciprocal factors alone supply the four-cycle but not its metric identity. -/
theorem reciprocal_cycle_without_metric :
    cycleMatrix 2 (1/2) ^ 4 = 1 ∧
      (cycleMatrix 2 (1/2)).conjTranspose * cycleMatrix 2 (1/2) ≠ 1 := by
  constructor
  · exact cycleMatrix_fourth_eq_one _ _ (by norm_num)
  · intro h
    have hc := ((cycleMatrix_metric_iff 2 (1/2)).1 h).1
    norm_num [map_ofNat] at hc

end HilbertPolya.FourChannelMetric
