import PrimeJacobianClassification

/-!
# Pole height of fixed field expressions

The intended field K is a function field on a smooth projective curve.
The index set I consists of geometric points. The height is the total
degree of poles. Its defining finite sum is expressed by an upper bound
on every finite partial sum and equality for some finite set. The equation
estimate uses the local maximum rule, so the two occurrences of X in the
cubic incur only three times its height.
-/

namespace CompactDualSpectrum

/-- Nonnegative pole orders and their total. Invariance of the total under
inversion encodes equality of total zeros and total poles. -/
structure PoleHeight (K I : Type*) [Field K] where
  pole : K → I → ℕ
  height : K → ℕ
  partial_le (x : K) (s : Finset I) : ∑ p ∈ s, pole x p ≤ height x
  attained (x : K) : ∃ s : Finset I, ∑ p ∈ s, pole x p = height x
  pole_one (p : I) : pole 1 p = 0
  pole_neg (x : K) (p : I) : pole (-x) p = pole x p
  pole_add (x y : K) (p : I) : pole (x+y) p ≤ max (pole x p) (pole y p)
  pole_mul (x y : K) (p : I) : pole (x*y) p ≤ pole x p + pole y p
  height_inv (x : K) : height x⁻¹ = height x

namespace PoleHeight

variable {K I : Type*} [Field K] (H : PoleHeight K I)

theorem total_bound {z x y : K} {m n : ℕ}
    (h : ∀ p : I, H.pole z p ≤ m * H.pole x p + n * H.pole y p) :
    H.height z ≤ m * H.height x + n * H.height y := by
  obtain ⟨s,hs⟩ := H.attained z
  rw [← hs]
  calc
    _ ≤ ∑ p ∈ s, (m * H.pole x p + n * H.pole y p) :=
      Finset.sum_le_sum (fun p _ => h p)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (H.partial_le x s))
        (Nat.mul_le_mul_left _ (H.partial_le y s))

theorem height_neg (x : K) : H.height (-x) = H.height x := by
  obtain ⟨s,hs⟩ := H.attained (-x)
  obtain ⟨t,ht⟩ := H.attained x
  refine le_antisymm ?_ ?_
  · rw [← hs]
    simp only [H.pole_neg]
    exact H.partial_le x s
  · rw [← ht]
    simpa only [H.pole_neg] using H.partial_le (-x) t

theorem pole_sub (x y : K) (p : I) :
    H.pole (x-y) p ≤ max (H.pole x p) (H.pole y p) := by
  simpa only [sub_eq_add_neg, H.pole_neg] using H.pole_add x (-y) p

theorem height_add (x y : K) : H.height (x+y) ≤ H.height x + H.height y := by
  simpa only [one_mul] using H.total_bound (x := x) (y := y) (m := 1) (n := 1)
    (z := x+y) (fun p => (H.pole_add x y p).trans (by omega))

theorem height_sub (x y : K) : H.height (x-y) ≤ H.height x + H.height y := by
  simpa only [sub_eq_add_neg, H.height_neg] using H.height_add x (-y)

theorem height_mul (x y : K) : H.height (x*y) ≤ H.height x + H.height y := by
  simpa only [one_mul] using H.total_bound (x := x) (y := y) (m := 1) (n := 1)
    (z := x*y) (fun p => by simpa only [one_mul] using H.pole_mul x y p)

theorem height_div (x y : K) : H.height (x/y) ≤ H.height x + H.height y := by
  simpa only [div_eq_mul_inv, H.height_inv] using H.height_mul x y⁻¹

/-- A depth budget for a fixed binary expression. The input rule allows
any functions of height at most three, including x, y and all constants.
Negation may be free. Division requires a nonzero field element. -/
inductive AtDepth (H : PoleHeight K I) : K → ℕ → Prop
  | leaf {x : K} (h : H.height x ≤ 3) : AtDepth H x 0
  | pad {x : K} {d : ℕ} : AtDepth H x d → AtDepth H x (d+1)
  | neg {x : K} {d : ℕ} : AtDepth H x d → AtDepth H (-x) d
  | add {x y : K} {d : ℕ} : AtDepth H x d → AtDepth H y d → AtDepth H (x+y) (d+1)
  | sub {x y : K} {d : ℕ} : AtDepth H x d → AtDepth H y d → AtDepth H (x-y) (d+1)
  | mul {x y : K} {d : ℕ} : AtDepth H x d → AtDepth H y d → AtDepth H (x*y) (d+1)
  | div {x y : K} {d : ℕ} : AtDepth H x d → AtDepth H y d → y ≠ 0 → AtDepth H (x/y) (d+1)

theorem formula_height {z : K} {d : ℕ} (hz : H.AtDepth z d) :
    H.height z ≤ 3 * 2^d := by
  induction hz with
  | leaf h => simpa using h
  | pad _ ih => rw [pow_succ]; omega
  | neg _ ih => rw [H.height_neg]; exact ih
  | add _ _ ih₁ ih₂ => exact (H.height_add _ _).trans (by rw [pow_succ]; omega)
  | sub _ _ ih₁ ih₂ => exact (H.height_sub _ _).trans (by rw [pow_succ]; omega)
  | mul _ _ ih₁ ih₂ => exact (H.height_mul _ _).trans (by rw [pow_succ]; omega)
  | div _ _ _ ih₁ ih₂ => exact (H.height_div _ _).trans (by rw [pow_succ]; omega)

private theorem pole_three (p : I) : H.pole 3 p = 0 := by
  have h₂ := H.pole_add 1 1 p
  have h₃ := H.pole_add (1+1) 1 p
  rw [show (3 : K) = 1+1+1 by ring]
  rw [H.pole_one] at h₂ h₃
  omega

theorem equation_height (X Y b : K) (hb : H.height b = 0) :
    H.height (Y^2 - (X^3 - 3*X + b)) ≤ 2 * H.height Y + 3 * H.height X := by
  apply H.total_bound
  intro p
  have hb₀ : H.pole b p = 0 := Nat.eq_zero_of_le_zero (by
    simpa only [Finset.sum_singleton, hb] using H.partial_le b {p})
  have hY : H.pole (Y^2) p ≤ 2 * H.pole Y p := by
    simpa only [sq, two_mul] using H.pole_mul Y Y p
  have hX : H.pole (X^3) p ≤ 3 * H.pole X p := by
    rw [pow_succ, sq]
    have h₂ := H.pole_mul X X p
    have h₃ := H.pole_mul (X*X) X p
    omega
  have h₃ := H.pole_mul 3 X p
  rw [H.pole_three] at h₃
  have h₄ := H.pole_sub (X^3) (3*X) p
  have h₅ := H.pole_add (X^3 - 3*X) b p
  have h₆ := H.pole_sub (Y^2) (X^3 - 3*X + b) p
  omega

theorem residual_height {X Y : K} {d : ℕ} (hX : H.AtDepth X d) (hY : H.AtDepth Y d)
    (b : K) (hb : H.height b = 0) :
    H.height (Y^2 - (X^3 - 3*X + b)) ≤ 15 * 2^d := by
  have hx := H.formula_height hX
  have hy := H.formula_height hY
  exact (H.equation_height X Y b hb).trans (by omega)

end PoleHeight
end CompactDualSpectrum

#print axioms CompactDualSpectrum.PoleHeight.total_bound
#print axioms CompactDualSpectrum.PoleHeight.formula_height
#print axioms CompactDualSpectrum.PoleHeight.equation_height
#print axioms CompactDualSpectrum.PoleHeight.residual_height
