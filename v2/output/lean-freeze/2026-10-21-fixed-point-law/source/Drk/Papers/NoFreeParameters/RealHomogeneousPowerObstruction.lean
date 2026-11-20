import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
A real homogeneous power kernel of degree at least two cannot reproduce
through one common linear evaluation of its point-section products. The
obstruction compares the coefficient of degree two in two polynomial
identities, which require the same real monomial moment to be both zero
and nonzero.
-/

noncomputable section
namespace Drk.FPL.RealHomogeneousPowerObstruction

open MeasureTheory
open scoped BigOperators

/-- The literal homogeneous real power kernel in two coordinates. -/
-- Review role: SUPPORT | RealHomogeneousPowerObstruction.kernel
def kernel (p : ℕ) (x y : Fin 2 → ℝ) : ℝ := (x 0 * y 0 + x 1 * y 1) ^ p

private def momentPolynomial {Ω : Type*} (L : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (a b c : Ω → ℝ) (p : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (p + 1), Polynomial.monomial k
    ((p.choose k : ℝ) * L (fun z => a z * b z ^ (p - k) * c z ^ k))

private theorem momentPolynomial_eval {Ω : Type*} (L : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (a b c : Ω → ℝ) (p : ℕ) (t : ℝ) :
    (momentPolynomial L a b c p).eval t = L (fun z => a z * (b z + t * c z) ^ p) := by
  have hfun : (fun z => a z * (b z + t * c z) ^ p) =
      ∑ k ∈ Finset.range (p + 1), ((p.choose k : ℝ) * t ^ k) •
        (fun z => a z * b z ^ (p - k) * c z ^ k) := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_comm (b z), add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow]
    ring
  rw [hfun]
  simp only [momentPolynomial, Polynomial.eval_finset_sum, Polynomial.eval_monomial,
    map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem momentPolynomial_coeff {Ω : Type*} (L : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (a b c : Ω → ℝ) (p k : ℕ) (hk : k ≤ p) :
    (momentPolynomial L a b c p).coeff k =
      (p.choose k : ℝ) * L (fun z => a z * b z ^ (p - k) * c z ^ k) := by
  simp [momentPolynomial, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
    Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]

private theorem moment_coefficient {Ω : Type*} (L : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (a b c : Ω → ℝ) (p k : ℕ) (hk : k ≤ p) (q : Polynomial ℝ)
    (h : ∀ t : ℝ, L (fun z => a z * (b z + t * c z) ^ p) = q.eval t) :
    (p.choose k : ℝ) * L (fun z => a z * b z ^ (p - k) * c z ^ k) = q.coeff k := by
  have heq : momentPolynomial L a b c p = q :=
    Polynomial.funext (fun t => (momentPolynomial_eval L a b c p t).trans (h t))
  rw [← momentPolynomial_coeff L a b c p k hk, heq]

/-- No common linear rule can reproduce a real homogeneous kernel of any
natural degree at least two. Labels are arbitrary and no continuity or
positivity of the rule is assumed. -/
-- Review role: MAIN | RealHomogeneousPowerObstruction.no_linear_reproduction
theorem no_linear_reproduction {Ω : Type*} (p : ℕ) (hp : 2 ≤ p)
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (label : Ω → Fin 2 → ℝ)
    (hrep : ∀ x y : Fin 2 → ℝ,
      L (fun z => kernel p x (label z) * kernel p (label z) y) = kernel p x y) :
    False := by
  let a : Ω → ℝ := fun z => label z 0
  let b : Ω → ℝ := fun z => label z 1
  have hz := moment_coefficient L (fun z => a z ^ p) a b p 2 hp 1 (by
    intro t
    simpa [kernel, a, b, mul_comm] using hrep ![1, 0] ![1, t])
  simp only [Polynomial.coeff_one, show (2 : ℕ) ≠ 0 by decide, if_false] at hz
  have hc : (p.choose 2 : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hp
  have hm : L (fun z => a z ^ (2 * p - 2) * b z ^ 2) = 0 := by
    have hzero := (mul_eq_zero.mp hz).resolve_left hc
    have hexp : p + (p - 2) = 2 * p - 2 := by omega
    simpa only [← pow_add, hexp] using hzero
  have hd := moment_coefficient L (fun _ => 1) a b (2 * p) 2 (by omega)
      (Polynomial.expand ℝ 2 ((1 + Polynomial.X) ^ p)) (by
    intro t
    have h := hrep ![1, t] ![1, t]
    simpa [kernel, a, b, mul_comm, ← pow_two, ← pow_mul,
      Polynomial.expand_eq_comp_X_pow] using h)
  simp only [one_mul] at hd
  rw [hm, mul_zero, Polynomial.coeff_expand (by decide : 0 < 2)] at hd
  norm_num [Polynomial.coeff_one_add_X_pow] at hd
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  linarith

private def integrableFunctions {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Submodule ℝ (Ω → ℝ) where
  carrier := {f | Integrable f μ}
  zero_mem' := integrable_zero _ _ _
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun c _ hf => hf.smul c

private def integralLinear {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    integrableFunctions μ →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f.val x ∂μ
  map_add' f g := integral_add f.property g.property
  map_smul' c _ := integral_const_mul c _

/-- Algebraically extend integration from its vector subspace of integrable
functions. No assertion that the total integral is globally linear is used. -/
private theorem exists_integralExtension {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    ∃ L : (Ω → ℝ) →ₗ[ℝ] ℝ, ∀ f, Integrable f μ → L f = ∫ x, f x ∂μ := by
  obtain ⟨L, hL⟩ := (integralLinear μ).exists_extend
  refine ⟨L, ?_⟩
  intro f hf
  exact congrArg (fun F => F ⟨f, hf⟩) hL

/-- No positive point-sampling measure reproduces the literal real power
kernel of degree at least two. Labels need not lie on a sphere. -/
-- Review role: MAIN | RealHomogeneousPowerObstruction.no_reproducing_measure
theorem no_reproducing_measure {Ω : Type*} [MeasurableSpace Ω]
    (p : ℕ) (hp : 2 ≤ p) (μ : Measure Ω) (label : Ω → Fin 2 → ℝ)
    (hint : ∀ x y, Integrable (fun z => kernel p x (label z) * kernel p (label z) y) μ)
    (hrep : ∀ x y,
      (∫ z, kernel p x (label z) * kernel p (label z) y ∂μ) = kernel p x y) : False := by
  obtain ⟨L, hL⟩ := exists_integralExtension μ
  apply no_linear_reproduction p hp L label
  intro x y
  rw [hL _ (hint x y), hrep]

section Ambient

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal degree-`p` real homogeneous kernel on a finite carrier. -/
-- Review role: SUPPORT | RealHomogeneousPowerObstruction.ambientKernel
def ambientKernel (p : ℕ) (x y : ι → ℝ) : ℝ := (∑ k, x k * y k) ^ p

private def coordinateProbe (i j : ι) (x : Fin 2 → ℝ) : ι → ℝ :=
  Pi.single i (x 0) + Pi.single j (x 1)

private theorem coordinateProbe_left (p : ℕ) (i j : ι) (x : Fin 2 → ℝ) (y : ι → ℝ) :
    ambientKernel p (coordinateProbe i j x) y = kernel p x ![y i, y j] := by
  simp [ambientKernel, coordinateProbe, kernel, add_mul, Finset.sum_add_distrib,
    Pi.single_apply, ite_mul]

private theorem coordinateProbe_right (p : ℕ) (i j : ι) (x : Fin 2 → ℝ) (y : ι → ℝ) :
    ambientKernel p y (coordinateProbe i j x) = kernel p ![y i, y j] x := by
  simp [ambientKernel, coordinateProbe, kernel, mul_add, Finset.sum_add_distrib,
    Pi.single_apply, mul_ite]

omit [Fintype ι] in
private theorem coordinateProbe_eval (i j : ι) (hij : i ≠ j) (x : Fin 2 → ℝ) :
    ![coordinateProbe i j x i, coordinateProbe i j x j] = x := by
  ext k
  fin_cases k <;> simp [coordinateProbe, hij, hij.symm]

/-- Two distinct coordinates suffice for the linear obstruction in every
finite real dimension. All other sampling coordinates remain unrestricted. -/
-- Review role: MAIN | RealHomogeneousPowerObstruction.no_ambient_linear_reproduction
theorem no_ambient_linear_reproduction {Ω : Type*} (p : ℕ) (hp : 2 ≤ p)
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (label : Ω → ι → ℝ) (i j : ι) (hij : i ≠ j)
    (hrep : ∀ x y,
      L (fun z => ambientKernel p x (label z) * ambientKernel p (label z) y) =
        ambientKernel p x y) : False := by
  apply no_linear_reproduction p hp L (fun z => ![label z i, label z j])
  intro x y
  simpa only [coordinateProbe_left, coordinateProbe_right, coordinateProbe_eval i j hij]
    using hrep (coordinateProbe i j x) (coordinateProbe i j y)

/-- No common positive point-sampling measure reproduces a real homogeneous
power of degree at least two on a carrier with two distinct coordinates. -/
-- Review role: MAIN | RealHomogeneousPowerObstruction.no_ambient_reproducing_measure
theorem no_ambient_reproducing_measure {Ω : Type*} [MeasurableSpace Ω]
    (p : ℕ) (hp : 2 ≤ p) (μ : Measure Ω) (label : Ω → ι → ℝ)
    (i j : ι) (hij : i ≠ j)
    (hint : ∀ x y, Integrable (fun z =>
      ambientKernel p x (label z) * ambientKernel p (label z) y) μ)
    (hrep : ∀ x y, (∫ z, ambientKernel p x (label z) *
      ambientKernel p (label z) y ∂μ) = ambientKernel p x y) : False := by
  obtain ⟨L, hL⟩ := exists_integralExtension μ
  apply no_ambient_linear_reproduction p hp L label i j hij
  intro x y
  rw [hL _ (hint x y), hrep]

end Ambient
end Drk.FPL.RealHomogeneousPowerObstruction
