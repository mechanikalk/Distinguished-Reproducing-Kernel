import SelbergZeta.MatrixFactors

/-!
The determinant Euler product for arbitrary finite-dimensional unitary matrices.
Lengths still carry explicit geometric hypotheses; no quotient is constructed here.
-/

noncomputable section

open Complex Filter Topology

namespace SelbergZeta

variable {P n : Type*} [Fintype n] [DecidableEq n]

def determinantFactor (length : P → ℝ) (U : P → Matrix.unitaryGroup n ℂ)
    (s : ℂ) (i : P × ℕ) : ℂ :=
  (1 - term length s i • (U i.1 : Matrix n n ℂ)).det

def determinantEulerProduct (length : P → ℝ) (U : P → Matrix.unitaryGroup n ℂ)
    (s : ℂ) : ℂ := ∏' i : P × ℕ, determinantFactor length U s i

/-- The one-dimensional trivial representation recovers the scalar product. -/
theorem determinantEulerProduct_trivial (length : P → ℝ) (s : ℂ) :
    determinantEulerProduct length (fun _ ↦ (1 : Matrix.unitaryGroup (Fin 1) ℂ)) s =
      eulerProduct length s := by
  simp [determinantEulerProduct, determinantFactor, eulerProduct, factor]

theorem norm_determinantFactor_sub_one_le (length : P → ℝ)
    (U : P → Matrix.unitaryGroup n ℂ) (hl : ∀ p, 0 < length p)
    {s : ℂ} (hs : 0 < s.re) (i : P × ℕ) :
    ‖determinantFactor length U s i - 1‖ ≤
      ((Fintype.card (Equiv.Perm n) : ℝ) * 3 ^ Fintype.card n) * ‖term length s i‖ :=
  norm_det_one_sub_unitary_le (U i.1) (term_norm_lt_one length hl hs i).le

theorem determinantFactor_ne_zero (length : P → ℝ)
    (U : P → Matrix.unitaryGroup n ℂ) (hl : ∀ p, 0 < length p)
    {s : ℂ} (hs : 0 < s.re) (i : P × ℕ) : determinantFactor length U s i ≠ 0 :=
  det_one_sub_unitary_ne_zero (U i.1) (term_norm_lt_one length hl hs i)

theorem differentiable_determinantFactor (length : P → ℝ)
    (U : P → Matrix.unitaryGroup n ℂ) (i : P × ℕ) :
    Differentiable ℂ (fun s ↦ determinantFactor length U s i) := by
  unfold determinantFactor
  simp only [Matrix.det_apply', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  unfold term
  fun_prop

theorem summable_norm_determinantFactor_sub_one (length : P → ℝ)
    (U : P → Matrix.unitaryGroup n ℂ) {a σ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hσ : Summable fun p ↦ Real.exp (-σ * length p))
    {s : ℂ} (hsσ : σ ≤ s.re) (hs : 0 < s.re) :
    Summable fun i ↦ ‖determinantFactor length U s i - 1‖ := by
  exact ((summable_norm_term length ha hl hσ hsσ).mul_left
    ((Fintype.card (Equiv.Perm n) : ℝ) * 3 ^ Fintype.card n)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _)
      (norm_determinantFactor_sub_one_le length U (fun p ↦ ha.trans_le (hl p)) hs)

theorem multipliable_determinantFactor (length : P → ℝ)
    (U : P → Matrix.unitaryGroup n ℂ) {a σ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hσ : Summable fun p ↦ Real.exp (-σ * length p))
    {s : ℂ} (hsσ : σ ≤ s.re) (hs : 0 < s.re) :
    Multipliable (determinantFactor length U s) := by
  have h := multipliable_one_add_of_summable
    (summable_norm_determinantFactor_sub_one length U ha hl hσ hsσ hs)
  simpa only [add_sub_cancel] using h

theorem determinantEulerProduct_ne_zero (length : P → ℝ)
    (U : P → Matrix.unitaryGroup n ℂ) {a σ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hσ : Summable fun p ↦ Real.exp (-σ * length p))
    {s : ℂ} (hsσ : σ ≤ s.re) (hs : 0 < s.re) :
    determinantEulerProduct length U s ≠ 0 := by
  have h := tprod_one_add_ne_zero_of_summable
    (f := fun i ↦ determinantFactor length U s i - 1)
    (by simpa only [add_sub_cancel] using
      determinantFactor_ne_zero length U (fun p ↦ ha.trans_le (hl p)) hs)
    (summable_norm_determinantFactor_sub_one length U ha hl hσ hsσ hs)
  simpa only [determinantEulerProduct, add_sub_cancel] using h

theorem hasProdLocallyUniformlyOn_determinantFactor (length : P → ℝ)
    (U : P → Matrix.unitaryGroup n ℂ) {a σ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p) (hσpos : 0 ≤ σ)
    (hσ : Summable fun p ↦ Real.exp (-σ * length p)) :
    HasProdLocallyUniformlyOn (fun i s ↦ determinantFactor length U s i)
      (determinantEulerProduct length U) {s : ℂ | σ < s.re} := by
  let C : ℝ := (Fintype.card (Equiv.Perm n) : ℝ) * 3 ^ Fintype.card n
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hm := (summable_majorant length ha hσ).mul_left C
  have h := hm.hasProdLocallyUniformlyOn_one_add
    (f := fun i s ↦ determinantFactor length U s i - 1)
    (isOpen_lt continuous_const Complex.continuous_re)
    (Filter.Eventually.of_forall fun i s hs ↦ by
      calc
        _ ≤ C * ‖term length s i‖ :=
          norm_determinantFactor_sub_one_le length U (fun p ↦ ha.trans_le (hl p))
            (hσpos.trans_lt hs) i
        _ ≤ C * (Real.exp (-σ * length i.1) * Real.exp (-a) ^ i.2) :=
          mul_le_mul_of_nonneg_left
            (norm_term_le length hl (fun p ↦ ha.le.trans (hl p)) hs.le i) hC)
    (fun i ↦ ((differentiable_determinantFactor length U i).sub_const 1).continuous.continuousOn)
  simpa only [add_sub_cancel, determinantEulerProduct] using h

theorem differentiableOn_determinantEulerProduct (length : P → ℝ)
    (U : P → Matrix.unitaryGroup n ℂ) {a σ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p) (hσpos : 0 ≤ σ)
    (hσ : Summable fun p ↦ Real.exp (-σ * length p)) :
    DifferentiableOn ℂ (determinantEulerProduct length U) {s : ℂ | σ < s.re} := by
  apply (hasProdLocallyUniformlyOn_determinantFactor length U ha hl hσpos hσ).differentiableOn
  · exact Filter.Eventually.of_forall fun t ↦ by
      classical
      apply DifferentiableOn.fun_finset_prod
      intro i _
      exact (differentiable_determinantFactor length U i).differentiableOn
  · exact isOpen_lt continuous_const Complex.continuous_re

theorem determinantEulerProduct_eq_iterated (length : P → ℝ)
    (U : P → Matrix.unitaryGroup n ℂ) {a σ : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p)
    (hσ : Summable fun p ↦ Real.exp (-σ * length p))
    {s : ℂ} (hsσ : σ ≤ s.re) (hs : 0 < s.re) :
    determinantEulerProduct length U s = ∏' p, ∏' k : ℕ, determinantFactor length U s (p, k) := by
  apply (multipliable_determinantFactor length U ha hl hσ hsσ hs).tprod_prod'
  intro p
  have h := multipliable_one_add_of_summable
    ((summable_norm_determinantFactor_sub_one length U ha hl hσ hsσ hs).prod_factor p)
  simpa only [add_sub_cancel] using h

theorem differentiableOn_determinantEulerProduct_of_summable_above
    (length : P → ℝ) (U : P → Matrix.unitaryGroup n ℂ) {a b : ℝ}
    (ha : 0 < a) (hl : ∀ p, a ≤ length p) (hb : 0 ≤ b)
    (hsum : ∀ σ : ℝ, b < σ → Summable fun p ↦ Real.exp (-σ * length p)) :
    DifferentiableOn ℂ (determinantEulerProduct length U) {s : ℂ | b < s.re} := by
  intro s hs
  let σ := (b + s.re) / 2
  have hbσ : b < σ := by dsimp [σ]; change b < s.re at hs; linarith
  have hσs : σ < s.re := by dsimp [σ]; change b < s.re at hs; linarith
  have hd := differentiableOn_determinantEulerProduct length U ha hl (hb.trans hbσ.le)
    (hsum σ hbσ)
  exact (hd.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hσs)).differentiableWithinAt

end SelbergZeta
