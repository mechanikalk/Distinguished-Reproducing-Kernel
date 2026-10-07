import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The analytic Euler-product layer, with geometric hypotheses explicit.
No identification with a hyperbolic surface is asserted in this module.
-/

noncomputable section

open Complex Filter Topology

namespace SelbergZeta

variable {P : Type*}

/-- The exponential removed from one Euler factor. -/
def term (length : P → ℝ) (s : ℂ) (i : P × ℕ) : ℂ :=
  Complex.exp (-((s + i.2) * (length i.1 : ℂ)))

/-- A single factor, with the shift starting at zero. -/
def factor (length : P → ℝ) (s : ℂ) (i : P × ℕ) : ℂ :=
  1 - term length s i

/-- The unordered product; meaningful convergence is proved separately. -/
def eulerProduct (length : P → ℝ) (s : ℂ) : ℂ :=
  ∏' i : P × ℕ, factor length s i

theorem norm_term (length : P → ℝ) (s : ℂ) (i : P × ℕ) :
    ‖term length s i‖ = Real.exp (-((s.re + i.2) * length i.1)) := by
  simp [term, Complex.norm_exp]

theorem term_norm_lt_one (length : P → ℝ) (hpos : ∀ p, 0 < length p)
    {s : ℂ} (hs : 0 < s.re) (i : P × ℕ) : ‖term length s i‖ < 1 := by
  rw [norm_term, Real.exp_lt_one_iff]
  have : 0 ≤ (i.2 : ℝ) := Nat.cast_nonneg _
  exact neg_neg_of_pos (mul_pos (by linarith) (hpos i.1))

theorem factor_ne_zero (length : P → ℝ) (hpos : ∀ p, 0 < length p)
    {s : ℂ} (hs : 0 < s.re) (i : P × ℕ) : factor length s i ≠ 0 := by
  intro h
  have ht : term length s i = 1 := (sub_eq_zero.mp h).symm
  have := term_norm_lt_one length hpos hs i
  simp [ht] at this

/-- A summable majorant separating the primitive and shift indices. -/
theorem norm_term_le (length : P → ℝ) {a σ : ℝ}
    (ha : ∀ p, a ≤ length p) (hpos : ∀ p, 0 ≤ length p)
    {s : ℂ} (hs : σ ≤ s.re) (i : P × ℕ) :
    ‖term length s i‖ ≤
      Real.exp (-σ * length i.1) * Real.exp (-a) ^ i.2 := by
  rw [norm_term, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right hs (hpos i.1)
  have h₂ := mul_le_mul_of_nonneg_left (ha i.1) (Nat.cast_nonneg i.2 : (0 : ℝ) ≤ i.2)
  nlinarith

theorem summable_majorant (length : P → ℝ) {a σ : ℝ} (ha : 0 < a)
    (hσ : Summable fun p ↦ Real.exp (-σ * length p)) :
    Summable (fun i : P × ℕ ↦
      Real.exp (-σ * length i.1) * Real.exp (-a) ^ i.2) := by
  have hg : Summable (fun n : ℕ ↦ Real.exp (-a) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  exact hσ.mul_of_nonneg hg (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ by positivity)

/-- Absolute convergence from a positive lower length bound and primitive summability. -/
theorem summable_norm_term (length : P → ℝ) {a σ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hσ : Summable fun p ↦ Real.exp (-σ * length p))
    {s : ℂ} (hs : σ ≤ s.re) : Summable fun i ↦ ‖term length s i‖ := by
  exact (summable_majorant length ha hσ).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_term_le length hl (fun p ↦ (ha.le.trans (hl p))) hs)

theorem multipliable_factor (length : P → ℝ) {a σ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hσ : Summable fun p ↦ Real.exp (-σ * length p))
    {s : ℂ} (hs : σ ≤ s.re) : Multipliable (factor length s) := by
  have h := summable_norm_term length ha hl hσ hs
  simpa [factor, sub_eq_add_neg] using
    (multipliable_one_add_of_summable (f := fun i ↦ -term length s i) (by simpa using h))

theorem eulerProduct_ne_zero (length : P → ℝ) {a σ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hσ : Summable fun p ↦ Real.exp (-σ * length p))
    {s : ℂ} (hs : σ ≤ s.re) (hspos : 0 < s.re) : eulerProduct length s ≠ 0 := by
  have h := summable_norm_term length ha hl hσ hs
  simpa [eulerProduct, factor, sub_eq_add_neg] using
    (tprod_one_add_ne_zero_of_summable (f := fun i ↦ -term length s i)
      (by simpa [sub_eq_add_neg, factor] using
        factor_ne_zero length (fun p ↦ ha.trans_le (hl p)) hspos)
      (by simpa using h))

theorem hasProdLocallyUniformlyOn_factor (length : P → ℝ) {a σ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hσ : Summable fun p ↦ Real.exp (-σ * length p)) :
    HasProdLocallyUniformlyOn (fun i s ↦ factor length s i) (eulerProduct length)
      {s : ℂ | σ < s.re} := by
  have hopen : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h := (summable_majorant length ha hσ).hasProdLocallyUniformlyOn_one_add
    (f := fun i s ↦ -term length s i) hopen
    (Filter.Eventually.of_forall fun i s hs ↦ by
      simpa only [norm_neg] using
        norm_term_le length hl (fun p ↦ ha.le.trans (hl p)) hs.le i)
    (fun i ↦ by unfold term; fun_prop)
  simpa [factor, eulerProduct, sub_eq_add_neg] using h

theorem differentiableOn_eulerProduct (length : P → ℝ) {a σ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hσ : Summable fun p ↦ Real.exp (-σ * length p)) :
    DifferentiableOn ℂ (eulerProduct length) {s : ℂ | σ < s.re} := by
  apply (hasProdLocallyUniformlyOn_factor length ha hl hσ).differentiableOn
  · exact Filter.Eventually.of_forall fun t ↦ by
      classical
      apply DifferentiableOn.fun_finset_prod
      intro i _
      unfold factor term
      fun_prop
  · exact isOpen_lt continuous_const Complex.continuous_re

/-- Equality with the usual product first over primitive classes, then over shifts. -/
theorem eulerProduct_eq_iterated (length : P → ℝ) {a σ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hσ : Summable fun p ↦ Real.exp (-σ * length p))
    {s : ℂ} (hs : σ ≤ s.re) :
    eulerProduct length s = ∏' p, ∏' k : ℕ, factor length s (p, k) := by
  apply (multipliable_factor length ha hl hσ hs).tprod_prod'
  intro p
  have h := (summable_norm_term length ha hl hσ hs).prod_factor p
  simpa [factor, sub_eq_add_neg] using
    (multipliable_one_add_of_summable (f := fun k ↦ -term length s (p, k)) (by simpa using h))

/-- Pointwise primitive summability on an open half-plane suffices for holomorphy there. -/
theorem differentiableOn_eulerProduct_of_summable_above
    (length : P → ℝ) {a b : ℝ} (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hsum : ∀ σ : ℝ, b < σ → Summable fun p ↦ Real.exp (-σ * length p)) :
    DifferentiableOn ℂ (eulerProduct length) {s : ℂ | b < s.re} := by
  intro s hs
  let σ := (b + s.re) / 2
  have hbσ : b < σ := by dsimp [σ]; change b < s.re at hs; linarith
  have hσs : σ < s.re := by dsimp [σ]; change b < s.re at hs; linarith
  have hdiff := differentiableOn_eulerProduct length ha hl (hsum σ hbσ)
  exact (hdiff.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hσs)).differentiableWithinAt

end SelbergZeta
