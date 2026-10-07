import SelbergZeta.WeakSobolevBootstrap
import SelbergZeta.QuotientChartTestPairing

/-! Bootstrap of a local distributional eigenfunction equation with a smooth
coefficient. The conclusions construct L² representatives of derivatives at
every finite order; no higher-order regularity is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped SchwartzMap LineDeriv Laplacian

namespace SelbergZeta

def LocalWeakSobolev (Ω : Set ℂ) (n : ℕ) (T : 𝓢'(ℂ, ℂ)) : Prop :=
  ∀ χ : 𝓢(ℂ, ℂ), HasCompactSupport χ → tsupport χ ⊆ Ω →
    WeakSobolev n (TemperedDistribution.smulLeftCLM ℂ χ T)

theorem schwartz_derivative_hasCompactSupport (χ : 𝓢(ℂ, ℂ))
    (hc : HasCompactSupport χ) (e : ℂ) : HasCompactSupport (⇑(∂_{e} χ : 𝓢(ℂ, ℂ))) :=
  hc.fderiv_apply ℝ e

theorem tempered_cutoff_laplacian_commutator (χ : 𝓢(ℂ, ℂ)) (T : 𝓢'(ℂ, ℂ)) :
    Δ (TemperedDistribution.smulLeftCLM ℂ χ T) =
      (2 : ℂ) • (∂_{(1 : ℂ)} (TemperedDistribution.smulLeftCLM ℂ (∂_{(1 : ℂ)} χ : 𝓢(ℂ, ℂ)) T) +
        ∂_{Complex.I} (TemperedDistribution.smulLeftCLM ℂ (∂_{Complex.I} χ : 𝓢(ℂ, ℂ)) T)) +
      (-1 : ℂ) • (TemperedDistribution.smulLeftCLM ℂ (∂_{(1 : ℂ)} (∂_{(1 : ℂ)} χ) : 𝓢(ℂ, ℂ)) T +
        TemperedDistribution.smulLeftCLM ℂ (∂_{Complex.I} (∂_{Complex.I} χ) : 𝓢(ℂ, ℂ)) T) +
      TemperedDistribution.smulLeftCLM ℂ χ (Δ T) := by
  rw [tempered_cutoff_laplacian Complex.orthonormalBasisOneI]
  simp only [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero,
    Matrix.cons_val_one, tempered_cutoff_product_derivative, two_smul, neg_one_smul]
  abel

/-- One bootstrap step. Compact localization and the proved commutator
allow gain of one order with only the preceding local order available. -/
theorem localWeakSobolev_eigen_step (n : ℕ) {Ω : Set ℂ} (T : 𝓢'(ℂ, ℂ))
    (a : 𝓢(ℂ, ℂ))
    (hf : locallyEqualTempered Ω (Δ T) (TemperedDistribution.smulLeftCLM ℂ a T))
    (hT : LocalWeakSobolev Ω (n + 1) T) : LocalWeakSobolev Ω (n + 2) T := by
  intro χ hc hs
  have hd (e : ℂ) := hT (∂_{e} χ) (schwartz_derivative_hasCompactSupport χ hc e)
    ((schwartz_lineDeriv_tsupport_subset χ e).trans hs)
  have hdd (e : ℂ) := hT (∂_{e} (∂_{e} χ))
    (schwartz_derivative_hasCompactSupport _ (schwartz_derivative_hasCompactSupport χ hc e) e)
    (((schwartz_lineDeriv_tsupport_subset _ _).trans (schwartz_lineDeriv_tsupport_subset _ _)).trans hs)
  apply weakSobolev_laplacian_gain n _ (hT χ hc hs).l2
  rw [tempered_cutoff_laplacian_commutator,
    tempered_cutoff_of_local_eq hf χ hc hs]
  apply (((hd 1).2 1).add ((hd Complex.I).2 Complex.I)).smul (2 : ℂ) |>.add
    (((hdd 1).1.add (hdd Complex.I).1).smul (-1 : ℂ)) |>.add
  have he : TemperedDistribution.smulLeftCLM ℂ χ (TemperedDistribution.smulLeftCLM ℂ a T) =
      TemperedDistribution.smulLeftCLM ℂ a (TemperedDistribution.smulLeftCLM ℂ χ T) := by
    rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply χ.hasTemperateGrowth a.hasTemperateGrowth,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply a.hasTemperateGrowth χ.hasTemperateGrowth]
    congr 2
    funext w
    exact mul_comm _ _
  rw [he]
  exact (hT χ hc hs).1.schwartz_mul a

/-- Every finite local Sobolev order follows from the weak H¹ equation.
The coefficient and the weak first-order regularity are the only inputs. -/
theorem localWeakSobolev_eigen_all {Ω : Set ℂ} (T : 𝓢'(ℂ, ℂ)) (a : 𝓢(ℂ, ℂ))
    (hf : locallyEqualTempered Ω (Δ T) (TemperedDistribution.smulLeftCLM ℂ a T))
    (hT : LocalWeakSobolev Ω 1 T) : ∀ n : ℕ, LocalWeakSobolev Ω n T := by
  have hp : ∀ n : ℕ, LocalWeakSobolev Ω (n + 1) T := by
    intro n
    induction n with
    | zero => exact hT
    | succ n ih => exact localWeakSobolev_eigen_step n T a hf ih
  intro n
  cases n with
  | zero => exact fun χ hc hs ↦ (hT χ hc hs).1
  | succ n => exact hp n

end SelbergZeta
