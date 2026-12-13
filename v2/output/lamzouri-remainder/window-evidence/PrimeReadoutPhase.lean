import PrimeReadoutConjugate
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Degrees of rational functions interpolating odd-order phases

A conjugation over ℚ squares all phases in a fixed odd-order cyclic
group, while fixing the rational inputs. In lowest terms p/q this
gives a polynomial σ(p) q² − σ(q) p² that vanishes at every input.
If this polynomial were identically zero then coprimality would force
both p and q to have degree zero.
-/

namespace CompactDualSpectrum.Readout

open Polynomial

private theorem constant_of_square_dvd (σ : ℂ →+* ℂ) (p : ℂ[X])
    (hd : p^2 ∣ p.map σ) (x y : ℂ) : p.eval x = p.eval y := by
  by_cases hp : p = 0
  · rw [hp, eval_zero, eval_zero]
  have h := (natDegree_le_of_dvd hd (Polynomial.map_ne_zero hp)).trans natDegree_map_le
  rw [natDegree_pow] at h
  rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0), eval_C, eval_C]

private theorem obstruction_ne_zero {A : Type*} (t u : A → ℂ)
    (hvar : ∃ x y, u x ≠ u y) (p q : ℂ[X]) (hcop : IsCoprime p q)
    (hq : ∀ x, q.eval (t x) ≠ 0)
    (hr : ∀ x, p.eval (t x) = u x * q.eval (t x)) (σ : ℂ →+* ℂ) :
    p.map σ * q^2 - q.map σ * p^2 ≠ 0 := by
  intro he
  have h := sub_eq_zero.mp he
  have hp2 : p^2 ∣ p.map σ :=
    (hcop.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right (by rw [h]; exact dvd_mul_left _ _)
  have hq2 : q^2 ∣ q.map σ :=
    (hcop.symm.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right (by rw [← h]; exact dvd_mul_left _ _)
  obtain ⟨x, y, hxy⟩ := hvar
  have hvals := constant_of_square_dvd σ p hp2 (t x) (t y)
  rw [hr, hr, constant_of_square_dvd σ q hq2 (t x) (t y)] at hvals
  exact hxy (mul_right_cancel₀ (hq y) hvals)

private theorem reduced_phase_bound {A : Type*} [Finite A]
    (σ : ℂ →+* ℂ) (t : A → ℚ) (ht : Function.Injective t) (u : A → ℂ)
    (hu : ∀ x, σ (u x) = u x ^ 2) (hvar : ∃ x y, u x ≠ u y)
    (p q : ℂ[X]) (hcop : IsCoprime p q)
    (hq : ∀ x, q.eval (t x : ℂ) ≠ 0)
    (hr : ∀ x, p.eval (t x : ℂ) = u x * q.eval (t x : ℂ)) :
    Nat.card A ≤ 3 * max p.natDegree q.natDegree := by
  let F := p.map σ * q^2 - q.map σ * p^2
  have hF : F ≠ 0 := obstruction_ne_zero (fun x => t x) u hvar p q hcop hq hr σ
  have hroot (x : A) : F.eval (t x : ℂ) = 0 := by
    have eval_sigma (g : ℂ[X]) : (g.map σ).eval (t x : ℂ) = σ (g.eval (t x : ℂ)) := by
      simpa only [map_ratCast] using Polynomial.eval_map_apply (p := g) σ (t x : ℂ)
    unfold F
    rw [eval_sub, eval_mul, eval_mul, eval_pow, eval_pow,
      eval_sigma, eval_sigma, hr, map_mul, hu]
    ring
  have hdeg : F.natDegree ≤ 3 * max p.natDegree q.natDegree := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      rw [natDegree_pow]
      have h : (p.map σ).natDegree ≤ p.natDegree := natDegree_map_le
      omega
    · apply natDegree_mul_le.trans
      rw [natDegree_pow]
      have h : (q.map σ).natDegree ≤ q.natDegree := natDegree_map_le
      omega
  apply le_trans _ hdeg
  letI := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card]
  by_contra! hlt
  exact hF (eq_zero_of_natDegree_lt_card_of_eval_eq_zero F
    ((Rat.cast_injective (α := ℂ)).comp ht) hroot hlt)

/-- A nonconstant assignment of n-th roots of unity at distinct rational inputs
with n odd forces a degree bound even for arbitrary complex coefficients. -/
theorem phase_bound {A : Type*} [Finite A] {n : ℕ} (hn : Odd n) {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ n) (t : A → ℚ) (ht : Function.Injective t) (u : A → ℂ)
    (hu : ∀ x, u x ^ n = 1) (hvar : ∃ x y, u x ≠ u y) (P Q : Polynomial ℂ)
    (hq : ∀ x, Q.eval (t x : ℂ) ≠ 0)
    (hr : ∀ x, P.eval (t x : ℂ) = u x * Q.eval (t x : ℂ)) :
    Nat.card A ≤ 3 * max P.natDegree Q.natDegree := by
  obtain ⟨σ, hσ⟩ := conjugate_square hn hz
  have hs (x : A) : σ (u x) = u x ^ 2 := by
    letI : NeZero n := ⟨hn.pos.ne'⟩
    obtain ⟨k, _, hk⟩ := hz.eq_pow_of_pow_eq_one (hu x)
    rw [← hk, map_pow, hσ, ← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
  have hQ : Q ≠ 0 := by
    obtain ⟨x, _⟩ := hvar
    intro h
    exact hq x (by rw [h, eval_zero])
  let g := GCDMonoid.gcd P Q
  let p := P / g
  let q := Q / g
  have hg : g ≠ 0 := gcd_ne_zero_of_right hQ
  have hp : g * p = P := EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_left _ _)
  have hd : g * q = Q := EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_right _ _)
  have hprod (x : A) : g.eval (t x : ℂ) ≠ 0 ∧ q.eval (t x : ℂ) ≠ 0 := by
    have he := hq x
    rw [← hd, eval_mul] at he
    exact mul_ne_zero_iff.mp he
  have hred (x : A) : p.eval (t x : ℂ) = u x * q.eval (t x : ℂ) := by
    have he := hr x
    rw [← hp, ← hd, eval_mul, eval_mul, mul_left_comm (u x)] at he
    exact mul_left_cancel₀ (hprod x).1 he
  refine (reduced_phase_bound σ.toRingEquiv.toRingHom t ht u hs hvar p q
    (isCoprime_div_gcd_div_gcd hQ) (fun x => (hprod x).2) hred).trans ?_
  exact Nat.mul_le_mul_left _ (max_le_max (natDegree_le_natDegree (degree_div_le P g))
    (natDegree_le_natDegree (degree_div_le Q g)))

#print axioms phase_bound

end CompactDualSpectrum.Readout
