import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The common statement for the arithmetic proof and the paper.
This file imports only Mathlib. No root predicate is changed. -/

namespace CompactDualSpectrum
open scoped ComplexConjugate

/-- An equality of labels and the ordinary positive adjoint on every coefficient. -/
def ZetaAdjointLaw : Prop :=
  ∀ (s : ℂ), riemannZeta s = 0 → (¬ ∃ k : ℕ, s = -2 * (k + 1)) →
    conj (1 - s) = s ∧ ∀ (t : ℝ) (a : ℂ),
      conj (Complex.exp ((s - 1 / 2) * (t : ℂ))) *
        (Complex.exp ((s - 1 / 2) * (t : ℂ)) * a) = a

theorem fixed_label_iff_line (s : ℂ) : conj (1 - s) = s ↔ s.re = 1 / 2 := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    simp only [Complex.conj_re, Complex.sub_re, Complex.one_re] at hr
    linarith
  · intro h
    apply Complex.ext
    · simp only [Complex.conj_re, Complex.sub_re, Complex.one_re]
      linarith
    · simp

/-- The statement used by the paper has precisely the strength of Mathlib's
arithmetic theorem. In particular even the pole exclusion is derived here. -/
theorem zetaAdjointLaw_iff : ZetaAdjointLaw ↔ RiemannHypothesis := by
  constructor
  · intro law s hz hnt _
    exact (fixed_label_iff_line s).mp (law s hz hnt).1
  · intro arith s hz hnt
    have hp : s ≠ 1 := by
      rintro rfl
      exact riemannZeta_ne_zero_of_one_le_re (by simp) hz
    have h := (fixed_label_iff_line s).mpr (arith s hz hnt hp)
    refine ⟨h, ?_⟩
    intro t a
    have hs : conj s = 1 - s := by
      rw [map_sub, map_one] at h
      calc
        conj s = 1 - (1 - conj s) := (sub_sub_cancel 1 (conj s)).symm
        _ = 1 - s := by rw [h]
    rw [← mul_assoc, ← Complex.exp_conj, ← Complex.exp_add]
    have hsum : conj ((s - 1 / 2) * (t : ℂ)) + (s - 1 / 2) * (t : ℂ) = 0 := by
      rw [map_mul, map_sub, hs, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
      ring
    rw [hsum, Complex.exp_zero, one_mul]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.fixed_label_iff_line
#print axioms CompactDualSpectrum.zetaAdjointLaw_iff
