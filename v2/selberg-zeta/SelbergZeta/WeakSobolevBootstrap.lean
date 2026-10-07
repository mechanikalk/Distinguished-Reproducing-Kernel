import SelbergZeta.TemperedLocalization

/-! Higher-order weak Sobolev regularity for tempered distributions.
Directional derivatives are represented by actual L² functions. Multiplication
by Schwartz coefficients preserves each finite order, and an L² Laplacian
with k weak derivatives supplies k+2 weak derivatives of the solution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory FourierTransform
open scoped SchwartzMap LineDeriv Laplacian

namespace SelbergZeta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def HasL2Representative (T : 𝓢'(E, ℂ)) : Prop :=
  ∃ u : Lp ℂ 2 (volume : Measure E), (u : 𝓢'(E, ℂ)) = T

/-- All weak directional derivatives up to the indicated order lie in L². -/
def WeakSobolev : ℕ → 𝓢'(E, ℂ) → Prop
  | 0, T => HasL2Representative T
  | n + 1, T => WeakSobolev n T ∧ ∀ e : E, WeakSobolev n (∂_{e} T)

theorem WeakSobolev.l2 {n : ℕ} {T : 𝓢'(E, ℂ)} (h : WeakSobolev n T) : HasL2Representative T := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

theorem WeakSobolev.add {n : ℕ} {T S : 𝓢'(E, ℂ)}
    (hT : WeakSobolev n T) (hS : WeakSobolev n S) : WeakSobolev n (T + S) := by
  induction n generalizing T S with
  | zero =>
    obtain ⟨u, rfl⟩ := hT
    obtain ⟨v, rfl⟩ := hS
    exact ⟨u + v, (Lp.toTemperedDistributionCLM ℂ volume 2).map_add u v⟩
  | succ n ih =>
    refine ⟨ih hT.1 hS.1, fun e ↦ ?_⟩
    rw [LineDeriv.lineDerivOp_add]
    exact ih (hT.2 e) (hS.2 e)

theorem WeakSobolev.smul {n : ℕ} {T : 𝓢'(E, ℂ)}
    (hT : WeakSobolev n T) (c : ℂ) : WeakSobolev n (c • T) := by
  induction n generalizing T with
  | zero =>
    obtain ⟨u, rfl⟩ := hT
    exact ⟨c • u, (Lp.toTemperedDistributionCLM ℂ volume 2).map_smul c u⟩
  | succ n ih =>
    refine ⟨ih hT.1, fun e ↦ ?_⟩
    rw [LineDeriv.lineDerivOp_smul]
    exact ih (hT.2 e)

theorem WeakSobolev.schwartz_mul {n : ℕ} {T : 𝓢'(E, ℂ)}
    (hT : WeakSobolev n T) (φ : 𝓢(E, ℂ)) :
    WeakSobolev n (TemperedDistribution.smulLeftCLM ℂ φ T) := by
  induction n generalizing T φ with
  | zero =>
    obtain ⟨u, rfl⟩ := hT
    exact ⟨schwartzCutoffL2 φ u, schwartzCutoffL2_tempered φ u⟩
  | succ n ih =>
    refine ⟨ih hT.1 φ, fun e ↦ ?_⟩
    rw [tempered_cutoff_product_derivative]
    exact (ih hT.1 (∂_{e} φ)).add (ih (hT.2 e) φ)

theorem tempered_lineDeriv_comm (e d : E) (T : 𝓢'(E, ℂ)) :
    ∂_{e} (∂_{d} T) = ∂_{d} (∂_{e} T) := by
  have he : 𝓕 (∂_{e} (∂_{d} T)) = 𝓕 (∂_{d} (∂_{e} T)) := by
    rw [weakSecondDerivative_fourier, weakSecondDerivative_fourier]
    congr 3
    funext x
    exact mul_comm _ _
  simpa only [fourierInv_fourier_eq] using congrArg (fun S : 𝓢'(E, ℂ) ↦ 𝓕⁻ S) he

theorem tempered_laplacian_lineDeriv (e : E) (T : 𝓢'(E, ℂ)) :
    Δ (∂_{e} T) = ∂_{e} (Δ T) := by
  rw [TemperedDistribution.laplacian_eq_sum (stdOrthonormalBasis ℝ E),
    TemperedDistribution.laplacian_eq_sum (stdOrthonormalBasis ℝ E), LineDeriv.lineDerivOp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [tempered_lineDeriv_comm (stdOrthonormalBasis ℝ E i) e T,
    tempered_lineDeriv_comm (stdOrthonormalBasis ℝ E i) e (∂_{stdOrthonormalBasis ℝ E i} T)]

/-- Elliptic gain of two weak derivatives, at every finite order. -/
theorem weakSobolev_laplacian_gain (n : ℕ) (T : 𝓢'(E, ℂ))
    (hT : HasL2Representative T) (hf : WeakSobolev n (Δ T)) :
    WeakSobolev (n + 2) T := by
  induction n generalizing T with
  | zero =>
    obtain ⟨u, rfl⟩ := hT
    obtain ⟨f, hf⟩ := hf
    have hfirst (e : E) : HasL2Representative (∂_{e} (u : 𝓢'(E, ℂ))) :=
      weakLaplacian_firstDerivative_L2 u f hf.symm e
    exact ⟨⟨⟨u, rfl⟩, hfirst⟩, fun e ↦ ⟨hfirst e,
      fun d ↦ weakLaplacian_secondDerivative_L2 u f hf.symm e d⟩⟩
  | succ n ih =>
    have hp := ih T hT hf.1
    refine ⟨hp, fun e ↦ ?_⟩
    apply ih (∂_{e} T) (hp.2 e).l2
    rw [tempered_laplacian_lineDeriv]
    exact hf.2 e

end SelbergZeta
