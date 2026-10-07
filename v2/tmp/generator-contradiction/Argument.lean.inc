/-!
Contradiction audit for the balanced generator, using the existing matrix
companion unchanged. Here the complex dimension is n+2, so the horizontal
multiplicity is n+1. This file proves uniqueness from the stated symmetry
and trace conditions; it does not assume that a kernel defect follows from
failure of horizontal symmetry.
-/

namespace GeneratorContradiction
open ReadOnlyIsotropicSelection

/-- The balanced rate is forced. A different horizontal rate contradicts
trace zero once the same generator has the proved axis form. -/
theorem balanced_form_by_contradiction {n : ℕ}
    (Q : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hflip : ∀ k, k ≠ 0 → flip k * Q = Q * flip k)
    (hswap : ∀ i j, i ≠ 0 → j ≠ 0 →
      ∀ r s, Q ((Equiv.swap i j) r) ((Equiv.swap i j) s) = Q r s)
    (htrace : Q.trace = 0) :
    Q = axisMatrix n (Q 0 0) (-Q 0 0 / ((n+1 : ℕ) : ℂ)) := by
  by_contra hne
  have hform := axis_form_of_covariance Q hflip hswap
  have hbalance : Q 0 0 + ((n+1 : ℕ) : ℂ) * Q 1 1 = 0 := by
    rw [hform, axis_trace] at htrace
    exact htrace
  have hm : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hrate : Q 1 1 = -Q 0 0 / ((n+1 : ℕ) : ℂ) := by
    apply (eq_div_iff hm).mpr
    linear_combination hbalance
  apply hne
  calc
    Q = axisMatrix n (Q 0 0) (Q 1 1) := hform
    _ = axisMatrix n (Q 0 0) (-Q 0 0 / ((n+1 : ℕ) : ℂ)) := by rw [hrate]

/-- The existing determinant theorem supplies trace zero; it is not a
second independent input. -/
theorem balanced_form_of_determinant_return {n : ℕ}
    (Q : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hflip : ∀ k, k ≠ 0 → flip k * Q = Q * flip k)
    (hswap : ∀ i j, i ≠ 0 → j ≠ 0 →
      ∀ r s, Q ((Equiv.swap i j) r) ((Equiv.swap i j) s) = Q r s)
    (hdet : ∀ t : ℝ, (eulerMatrix Q t).det = 1) :
    Q = axisMatrix n (Q 0 0) (-Q 0 0 / ((n+1 : ℕ) : ℂ)) :=
  balanced_form_by_contradiction Q hflip hswap
    (trace_zero_of_covariance_det_euler Q hflip hswap hdet)

/-- Negating the form yields a specific failure, not automatically a
kernel defect. This lists exactly what the contradiction must rule out. -/
theorem different_form_forces_failure {n : ℕ}
    (Q : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hne : Q ≠ axisMatrix n (Q 0 0) (-Q 0 0 / ((n+1 : ℕ) : ℂ))) :
    (∃ k, k ≠ 0 ∧ flip k * Q ≠ Q * flip k) ∨
    (∃ i j, i ≠ 0 ∧ j ≠ 0 ∧ ∃ r s,
      Q ((Equiv.swap i j) r) ((Equiv.swap i j) s) ≠ Q r s) ∨
    Q.trace ≠ 0 := by
  by_contra! h
  apply hne
  apply balanced_form_by_contradiction Q
  · intro k hk
    exact h.1 k hk
  · intro i j hi hj r s
    exact h.2.1 i j hi hj r s
  · exact h.2.2

/-- After choosing phase-rate units, this is exactly the Q_n formula.
Neither the kernel nor its measure is rescaled. -/
theorem normalized_balanced_form {n : ℕ}
    (Q : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hflip : ∀ k, k ≠ 0 → flip k * Q = Q * flip k)
    (hswap : ∀ i j, i ≠ 0 → j ≠ 0 →
      ∀ r s, Q ((Equiv.swap i j) r) ((Equiv.swap i j) s) = Q r s)
    (htrace : Q.trace = 0) (hphase : Q 0 0 = Complex.I) :
    Q = axisMatrix n Complex.I (-Complex.I / ((n+1 : ℕ) : ℂ)) := by
  simpa only [hphase] using balanced_form_by_contradiction Q hflip hswap htrace

#print axioms balanced_form_by_contradiction
#print axioms balanced_form_of_determinant_return
#print axioms different_form_forces_failure
#print axioms normalized_balanced_form
end GeneratorContradiction
