import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! PDF 7.15-7.18: exact finite tests and a conditional three-root endpoint.
These counterexamples concern proposed intermediate implications, not the
existence or nonexistence of a full DRK realization. -/
noncomputable section
namespace Particles.GenerationAudit
open Matrix

def unitaryCounterexample : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![Complex.I, 1, 1]

theorem pairing_preservation_not_self_adjoint :
    unitaryCounterexample.conjTranspose * unitaryCounterexample = 1 ∧
      ¬ unitaryCounterexample.IsHermitian := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [unitaryCounterexample, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal, Fin.sum_univ_succ, Complex.I_sq]
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 0).im) h
    norm_num [unitaryCounterexample, Matrix.conjTranspose_apply] at h00

def diagonalDepth (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![a,b,c]
def cubic (a b c x : ℝ) : ℝ := (x-a)*(x-b)*(x-c)
def cubicSlope (a b c x : ℝ) : ℝ :=
  (x-b)*(x-c) + (x-a)*(x-c) + (x-a)*(x-b)
def simpleCubicRoot (a b c x : ℝ) : Prop :=
  cubic a b c x = 0 ∧ cubicSlope a b c x ≠ 0

theorem diagonalDepth_hermitian (a b c : ℝ) : (diagonalDepth a b c).IsHermitian :=
  Matrix.isHermitian_diagonal _

theorem characteristic_eq_cubic (a b c x : ℝ) :
    (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - diagonalDepth a b c).det = cubic a b c x := by
  have h : x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - diagonalDepth a b c =
      diagonal ![x-a,x-b,x-c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalDepth, diagonal]
  rw [h, det_diagonal]
  simp [Fin.prod_univ_succ, cubic, mul_assoc]

theorem cubic_roots (a b c x : ℝ) :
    cubic a b c x = 0 ↔ x = a ∨ x = b ∨ x = c := by
  simp only [cubic, mul_eq_zero, sub_eq_zero]
  tauto

/-- The repeated-eigenvalue example is invertible too: operator rank is three. -/
theorem repeated_example_invertible : (diagonalDepth 1 1 2).det = 2 := by
  simp [diagonalDepth, det_diagonal, Fin.prod_univ_succ]

theorem repeated_example_only_one_simple_root (x : ℝ) :
    simpleCubicRoot 1 1 2 x ↔ x = 2 := by
  unfold simpleCubicRoot
  rw [cubic_roots]
  constructor
  · rintro ⟨h, hs⟩
    rcases h with h | h | h
    · subst x; norm_num [cubicSlope] at hs
    · subst x; norm_num [cubicSlope] at hs
    · exact h
  · intro h
    subst x
    norm_num [cubicSlope]

/-- Sufficient data for exactly three distinct admissible roots: the same
lock function is the characteristic cubic, the roots are distinct, and all
three pass the actual admissibility predicate. None is silently supplied. -/
theorem three_admissible_roots (N : ℝ → ℝ) (P : ℝ → Prop)
    (a b c scale : ℝ) (hscale : scale ≠ 0)
    (hN : ∀ x, N x = scale * cubic a b c x)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : P a) (hb : P b) (hc : P c) :
    (∀ x, N x = 0 ∧ P x ↔ x ∈ ({a,b,c} : Finset ℝ)) ∧
      ({a,b,c} : Finset ℝ).card = 3 := by
  classical
  constructor
  · intro x
    rw [hN, mul_eq_zero, or_iff_right hscale, cubic_roots]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact And.left
    · intro h
      refine ⟨h, ?_⟩
      rcases h with h | h | h <;> subst x <;> assumption
  · simp [hab, hac, hbc]

end Particles.GenerationAudit
