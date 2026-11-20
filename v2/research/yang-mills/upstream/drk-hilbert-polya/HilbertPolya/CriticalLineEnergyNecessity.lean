import HilbertPolya.ResponseEnergyRealization
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order

/-!
Positive energy necessity for the existing formal two-component response.

The Casimir parameter is arbitrary complex input. Energy adjointness forces
its band coefficient to be strictly negative real; in the Casimir coordinate
this is exactly the critical line away from its threshold. The band is the
faithful restriction of the already constructed formal radial response. No
arithmetic zero is assumed to belong to this positive-energy realization.
-/

noncomputable section
namespace HilbertPolya.CriticalLineEnergyNecessity
open HilbertPolya.ResponseJet HilbertPolya.JointKernelCharacteristic
open HilbertPolya.ResponseEnergyRealization
open scoped ComplexOrder

/-- The original response Hamiltonian, with no reality assumption on Casimir. -/
def generalHamiltonian (mu : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I) • responseBandMatrix mu

/-- A real diagonal energy metric, positive definite exactly when `w > 0`. -/
def diagonalEnergy (w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(w : ℂ), 1]

def EnergyAdjoint (mu : ℂ) (w : ℝ) : Prop :=
  (generalHamiltonian mu).conjTranspose * diagonalEnergy w =
    diagonalEnergy w * generalHamiltonian mu

def AdmitsPositiveEnergy (mu : ℂ) : Prop :=
  ∃ w : ℝ, 0 < w ∧ EnergyAdjoint mu w

theorem diagonalEnergy_posDef_iff (w : ℝ) :
    (diagonalEnergy w).PosDef ↔ 0 < w := by
  simp [diagonalEnergy, Matrix.posDef_diagonal_iff, Fin.forall_fin_two]

theorem energyAdjoint_iff (mu : ℂ) (w : ℝ) :
    EnergyAdjoint mu w ↔ (mu + 1) / 4 = -(w : ℂ) := by
  constructor
  · intro h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
    simp [generalHamiltonian, responseBandMatrix, diagonalEnergy,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h10
    have hw := (mul_left_cancel₀ Complex.I_ne_zero)
      (show Complex.I * (w : ℂ) = Complex.I * (-((mu + 1) / 4)) by
        simpa only [mul_neg] using h10)
    linear_combination hw
  · intro h
    unfold EnergyAdjoint
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [generalHamiltonian, responseBandMatrix, diagonalEnergy,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h]
    ring

theorem positive_energy_iff_casimir_region (mu : ℂ) :
    AdmitsPositiveEnergy mu ↔ mu.im = 0 ∧ mu.re < -1 := by
  constructor
  · rintro ⟨w, hw, hadj⟩
    have h := (energyAdjoint_iff mu w).mp hadj
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    constructor <;> linarith
  · rintro ⟨him, hre⟩
    refine ⟨-(mu.re + 1) / 4, by linarith, ?_⟩
    apply (energyAdjoint_iff _ _).mpr
    apply Complex.ext <;> simp [him]
    ring

/-- This formulation uses mathlib's positive-definite matrix predicate. -/
theorem positive_metric_iff_casimir_region (mu : ℂ) :
    (∃ w : ℝ, (diagonalEnergy w).PosDef ∧ EnergyAdjoint mu w) ↔
      mu.im = 0 ∧ mu.re < -1 := by
  simpa [AdmitsPositiveEnergy, diagonalEnergy_posDef_iff] using
    positive_energy_iff_casimir_region mu

theorem negative_square_positive_iff (s : ℂ) :
    (∃ w : ℝ, 0 < w ∧ -(s - 1 / 2)^2 = (w : ℂ)) ↔
      s.re = 1 / 2 ∧ s.im ≠ 0 := by
  constructor
  · rintro ⟨w, hw, h⟩
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [pow_two, Complex.mul_re, Complex.mul_im] at hre him
    have hi : s.im ≠ 0 := by
      intro hi
      rw [hi] at hre
      nlinarith [sq_nonneg (s.re - 1 / 2)]
    have hprod : (2 * s.re - 1) * s.im = 0 := by nlinarith [him]
    have hr : s.re = 1 / 2 := by
      have hzero := (mul_eq_zero.mp hprod).resolve_right hi
      linarith
    exact ⟨hr, hi⟩
  · rintro ⟨hr, hi⟩
    refine ⟨s.im^2, sq_pos_of_ne_zero hi, ?_⟩
    apply Complex.ext <;>
      simp [pow_two, Complex.mul_re, Complex.mul_im, hr]

theorem energyAdjoint_casimir_iff (s : ℂ) (w : ℝ) :
    EnergyAdjoint (casimir s) w ↔ -(s - 1 / 2)^2 = (w : ℂ) := by
  rw [energyAdjoint_iff]
  have hid : (casimir s + 1) / 4 = (s - 1 / 2)^2 := by
    dsimp [casimir]
    ring
  rw [hid]
  constructor <;> intro h <;> linear_combination -h

/-- Positive-definite energy exists exactly on the nonzero real-frequency axis. -/
theorem positive_energy_iff_critical_line (s : ℂ) :
    AdmitsPositiveEnergy (casimir s) ↔ s.re = 1 / 2 ∧ s.im ≠ 0 := by
  simpa [AdmitsPositiveEnergy, energyAdjoint_casimir_iff] using
    negative_square_positive_iff s

theorem positive_metric_iff_critical_line (s : ℂ) :
    (∃ w : ℝ, (diagonalEnergy w).PosDef ∧ EnergyAdjoint (casimir s) w) ↔
      s.re = 1 / 2 ∧ s.im ≠ 0 := by
  simpa [AdmitsPositiveEnergy, diagonalEnergy_posDef_iff] using
    positive_energy_iff_critical_line s

theorem energy_weight_unique (s : ℂ) (w : ℝ) (hw : 0 < w)
    (h : EnergyAdjoint (casimir s) w) : w = s.im^2 := by
  have hr := ((positive_energy_iff_critical_line s).mp ⟨w, hw, h⟩).1
  have he := congrArg Complex.re ((energyAdjoint_casimir_iff s w).mp h)
  simpa [pow_two, Complex.mul_re, Complex.mul_im, hr] using he.symm

theorem threshold_no_positive_energy : ¬ AdmitsPositiveEnergy (casimir (1 / 2)) := by
  rw [positive_energy_iff_critical_line]
  norm_num

theorem generalHamiltonian_real_frequency (tau : ℝ) :
    generalHamiltonian (-1 - 4 * (tau : ℂ)^2) = bandHamiltonian tau := by
  simp [generalHamiltonian, bandHamiltonian, bandGenerator_eq_actual]

theorem diagonalEnergy_real_frequency (tau : ℝ) :
    diagonalEnergy (tau^2) = energyMetric tau := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonalEnergy, energyMetric]

/-- Matrix restriction of the existing Hamiltonian on the full formal band. -/
theorem generalHamiltonian_on_actual_response (mu : ℂ) (f : PowerSeries ℂ)
    (hC : kernelResponseCasimir f = mu • f) (v : Fin 2 → ℂ) :
    responseHamiltonian (v 0 • f, v 1 • f) =
      (((generalHamiltonian mu).mulVec v) 0 • f,
        ((generalHamiltonian mu).mulVec v) 1 • f) := by
  simp only [responseHamiltonian, LinearMap.smul_apply]
  rw [kernelScaleGenerator_on_band _ f hC]
  apply Prod.ext <;> ext n <;>
    simp [generalHamiltonian, responseBandMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, smul_smul]
  ring_nf
  simp

theorem radialResponse_band_faithful (s : ℂ) :
    Function.Injective (fun v : Fin 2 → ℂ =>
      (v 0 • radialResponse s, v 1 • radialResponse s)) :=
  responseBand_embedding_injective _ (radialResponse_normalized s)

theorem radialResponse_hamiltonian_action (s : ℂ) (v : Fin 2 → ℂ) :
    responseHamiltonian (v 0 • radialResponse s, v 1 • radialResponse s) =
      (((generalHamiltonian (casimir s)).mulVec v) 0 • radialResponse s,
        ((generalHamiltonian (casimir s)).mulVec v) 1 • radialResponse s) :=
  generalHamiltonian_on_actual_response _ _ (radialResponse_casimir s) v

/-- Allowing an arbitrary positive Hermitian energy matrix does not enlarge
this band's permitted Casimir region. Its two diagonal energies already
force the same negative coefficient. -/
theorem diagonal_energy_of_positive_metric (mu : ℂ)
    (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : G.PosDef)
    (hadj : (generalHamiltonian mu).conjTranspose * G =
      G * generalHamiltonian mu) : AdmitsPositiveEnergy mu := by
  have hp0 := Complex.pos_iff.mp (hG.diag_pos (i := 0))
  have hp1 := Complex.pos_iff.mp (hG.diag_pos (i := 1))
  have h0 : G 0 0 = ((G 0 0).re : ℂ) := by
    apply Complex.ext <;> simp [hp0.2.symm]
  have h1 : G 1 1 = ((G 1 1).re : ℂ) := by
    apply Complex.ext <;> simp [hp1.2.symm]
  refine ⟨(G 0 0).re / (G 1 1).re, div_pos hp0.1 hp1.1, ?_⟩
  apply (energyAdjoint_iff _ _).mpr
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hadj
  simp [generalHamiltonian, responseBandMatrix, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply] at h10
  have hc : G 0 0 = -((mu + 1) / 4) * G 1 1 := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    simpa [mul_assoc, mul_comm, mul_left_comm] using h10
  rw [h0, h1] at hc
  have hn : ((G 1 1).re : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hp1.1
  push_cast
  apply (eq_neg_iff_add_eq_zero).mpr
  apply (mul_right_cancel₀ hn)
  field_simp
  linear_combination 4 * hc

theorem any_positive_metric_iff_casimir_region (mu : ℂ) :
    (∃ G : Matrix (Fin 2) (Fin 2) ℂ, G.PosDef ∧
      (generalHamiltonian mu).conjTranspose * G = G * generalHamiltonian mu) ↔
      mu.im = 0 ∧ mu.re < -1 := by
  constructor
  · rintro ⟨G, hG, hadj⟩
    exact (positive_energy_iff_casimir_region mu).mp
      (diagonal_energy_of_positive_metric mu G hG hadj)
  · intro h
    obtain ⟨w, hw, hadj⟩ := (positive_energy_iff_casimir_region mu).mpr h
    exact ⟨diagonalEnergy w, (diagonalEnergy_posDef_iff w).mpr hw, hadj⟩

theorem any_positive_metric_iff_critical_line (s : ℂ) :
    (∃ G : Matrix (Fin 2) (Fin 2) ℂ, G.PosDef ∧
      (generalHamiltonian (casimir s)).conjTranspose * G =
        G * generalHamiltonian (casimir s)) ↔
      s.re = 1 / 2 ∧ s.im ≠ 0 := by
  rw [any_positive_metric_iff_casimir_region,
    ← positive_energy_iff_casimir_region, positive_energy_iff_critical_line]

/-- Nonzero first-jet response is distinct from positive energy: it is present
for every formal parameter except the threshold, including off-axis ones. -/
theorem kernelScaleJet_second_ne_zero_iff (s : ℂ) :
    (kernelScaleJet s).2 ≠ 0 ↔ s ≠ 1 / 2 := by
  constructor
  · intro h hs
    apply h
    simp [kernelScaleJet, hs]
  · intro h hz
    have hc := congrArg (PowerSeries.coeff 0) hz
    simp [kernelScaleJet, radialResponse_normalized] at hc
    exact h (by simpa only [one_div] using sub_eq_zero.mp hc)

end HilbertPolya.CriticalLineEnergyNecessity
