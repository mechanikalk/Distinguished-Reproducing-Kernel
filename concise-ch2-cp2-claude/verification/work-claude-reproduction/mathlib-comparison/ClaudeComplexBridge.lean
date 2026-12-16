import ClaudeComplex
import ClaudeBridge
import Concise.FourFamilySelection
import Mathlib.MeasureTheory.Measure.Dirac

/-! The bridge on the complex and real planes, and the passage from a finite positive functional
to an actual measure. The last theorem states positive-measure reproduction of the complex cubic
in the literal form used by the four-family selection. This comparison uses Mathlib and Lean's
three standard axioms. -/

namespace Concise.ClaudeModel.Comparison
open Concise.ClaudeModel MeasureTheory
open scoped BigOperators

theorem complex_positive_reproduction :
    ∃ L : (P3 ℂ → ℂ) → ℂ, PosComb L ∧ Reproduces L :=
  reproduction_exists (F := ℂ) (j := Complex.I) Complex.I_mul_I (Complex.conj_I)

theorem real_no_linear_reproduction (L : (P3 ℝ → ℝ) → ℝ) (lin : Linear L) :
    ¬ChartReproduces L :=
  real_no_reproduction (F := ℝ) (fun _ => rfl) lin

/-- A finite positive functional is a finite sum of point evaluations with nonnegative real
weights. -/
theorem posComb_sum {L : (P3 ℂ → ℂ) → ℂ} (p : PosComb L) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (lab : Fin n → P3 ℂ), (∀ i, 0 ≤ w i) ∧
      ∀ g : P3 ℂ → ℂ, L g = ∑ i, (w i : ℂ) * g (lab i) := by
  induction p with
  | point z => exact ⟨1, fun _ => 1, fun _ => z, fun _ => zero_le_one, fun g => by simp [fpt]⟩
  | @add L M _ _ a b =>
    obtain ⟨n, w, lab, hw, hL⟩ := a
    obtain ⟨m, v, lab', hv, hM⟩ := b
    refine ⟨n + m, Fin.append w v, Fin.append lab lab', fun i => ?_, fun g => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using hw i
      · simpa using hv i
    · show L g + M g = _
      rw [hL, hM, Fin.sum_univ_add]
      simp
  | @scale c L _ a =>
    obtain ⟨n, w, lab, hw, hL⟩ := a
    refine ⟨n, fun i => Complex.normSq c * w i, lab,
      fun i => mul_nonneg (Complex.normSq_nonneg c) (hw i), fun g => ?_⟩
    show c * (starRingEnd ℂ) c * L g = _
    rw [hL, Complex.mul_conj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring

/-- Positive-measure reproduction of the complex cubic, in the form of
`Concise.FourFamilySelection.Reproduces`: a finite measure on a finite index set, with labels
in homogeneous coordinates. -/
theorem complex_measure_reproduction :
    ∃ (n : ℕ) (μ : Measure (Fin n)) (lab : Fin n → P3 ℂ),
      Concise.FourFamilySelection.Reproduces (kk : P3 ℂ → P3 ℂ → ℂ) (fun a b => a * b) μ lab := by
  obtain ⟨L, p, r⟩ := complex_positive_reproduction
  obtain ⟨n, w, lab, hw, hL⟩ := posComb_sum p
  let μ : Measure (Fin n) := ∑ i, (w i).toNNReal • Measure.dirac i
  have int (f : Fin n → ℂ) : ∫ a, f a ∂μ = ∑ i, (w i : ℂ) * f i := by
    simp only [μ]
    rw [integral_finset_sum_measure fun i _ => Integrable.of_finite]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_nnreal_measure, integral_dirac]
    show ((w i).toNNReal : ℝ) • f i = _
    rw [Real.coe_toNNReal _ (hw i), Complex.real_smul]
  refine ⟨n, μ, lab, fun x y => ⟨Integrable.of_finite, ?_⟩⟩
  rw [int, ← r x y, hL]

#print axioms complex_positive_reproduction
#print axioms real_no_linear_reproduction
#print axioms complex_measure_reproduction
end Concise.ClaudeModel.Comparison
