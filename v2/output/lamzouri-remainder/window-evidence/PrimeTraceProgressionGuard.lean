import PrimeTraceGuard
import PrimeTraceProgression

/-!
# Arbitrarily large semiprimes that leave both trace guards inactive

Take two distinct primes in the class −1 modulo a common multiple of
60 and the periods of the Jacobi symbols. Each symbol at their product
is the square of a common integer value. None can activate a negative
sign test.
-/

namespace CompactDualSpectrum

open GridComparison

private theorem trace_nonnegative_family (bound : ℕ) (S : Finset ℤ)
    (hS : ∀ a ∈ S, a ≠ 0) :
    ∃ p q : ℕ, bound < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ 5 < p ∧
      p % 20 = 19 ∧ p % 3 = 2 ∧ q % 20 = 19 ∧ q % 3 = 2 ∧
      ∀ a ∈ S, 0 ≤ jacobiSym a (p * q) := by
  let M := 60 * ∏ a ∈ S, a.natAbs
  have hM : M ≠ 0 := mul_ne_zero (by decide)
    (Finset.prod_ne_zero_iff.mpr fun a ha => (Int.natAbs_pos.mpr (hS a ha)).ne')
  have hc : (M - 1).Coprime M :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ M)).mpr (Nat.coprime_one_left M)
  obtain ⟨p, hb, hp, hpm⟩ := Nat.forall_exists_prime_gt_and_modEq (max bound 5) hM hc
  obtain ⟨q, hpq, hq, hqm⟩ := Nat.forall_exists_prime_gt_and_modEq p hM hc
  have residues {n : ℕ} (h : n ≡ M - 1 [MOD M]) : n % 20 = 19 ∧ n % 3 = 2 := by
    have hd : 60 ∣ M := dvd_mul_right 60 _
    have hm := Nat.mod_eq_zero_of_dvd hd
    have he : n % 60 = (M - 1) % 60 := h.of_dvd hd
    omega
  obtain ⟨hp20, hp3⟩ := residues hpm
  obtain ⟨hq20, hq3⟩ := residues hqm
  refine ⟨p, q, (le_max_left _ _).trans_lt hb, hpq, hp, hq, (le_max_right _ _).trans_lt hb,
    hp20, hp3, hq20, hq3, ?_⟩
  intro a ha
  have hd : 4 * a.natAbs ∣ M :=
    Nat.mul_dvd_mul (by decide : 4 ∣ 60) (Finset.dvd_prod_of_mem Int.natAbs ha)
  have he : jacobiSym a p = jacobiSym a q := by
    rw [jacobiSym.mod_right a (Nat.odd_iff.mpr (by omega : p % 2 = 1)),
      jacobiSym.mod_right a (Nat.odd_iff.mpr (by omega : q % 2 = 1))]
    exact congrArg (jacobiSym a) ((hpm.trans hqm.symm).of_dvd hd)
  rw [jacobiSym.mul_right' a hp.ne_zero hq.ne_zero, he, ← sq]
  exact sq_nonneg _

/-- Both seeds remain inactive on a family of products of two distinct primes. -/
theorem trace_guard_inactive_family (bound : ℕ) :
    ∃ p q : ℕ, bound < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ 5 < p ∧
      p % 20 = 19 ∧ p % 3 = 2 ∧ q % 20 = 19 ∧ q % 3 = 2 ∧
      traceNegativeSeed (p * q) bR.toNat = false ∧ traceNegativeSeed (p * q) xR = false := by
  let S : Finset ℤ := {(bR.toNat : ℤ) - 2, (bR.toNat : ℤ) + 2, (xR : ℤ) - 2, (xR : ℤ) + 2}
  have hS : ∀ a ∈ S, a ≠ 0 := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl | rfl | rfl) <;> decide +kernel
  obtain ⟨p, q, hb, hpq, hp, hq, h5, hp20, hp3, hq20, hq3, hs⟩ :=
    trace_nonnegative_family bound S hS
  have off (x : ℕ) (hx : (x : ℤ) - 2 ∈ S) : traceNegativeSeed (p * q) x = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [traceNegativeSeed, decide_eq_true_eq] at h
    have h0 := hs _ hx
    rw [h.1] at h0
    omega
  exact ⟨p, q, hb, hpq, hp, hq, h5, hp20, hp3, hq20, hq3,
    off _ (by simp [S]), off _ (by simp [S])⟩

theorem trace_guard_family (bound : ℕ) :
    ∃ p q : ℕ, bound < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ 5 < p ∧
      p % 20 = 19 ∧ p % 3 = 2 ∧ q % 20 = 19 ∧ q % 3 = 2 ∧ traceGuard (p * q) = true := by
  obtain ⟨p, q, hb, hpq, hp, hq, h5, hp20, hp3, hq20, hq3, hbR, hxR⟩ :=
    trace_guard_inactive_family bound
  exact ⟨p, q, hb, hpq, hp, hq, h5, hp20, hp3, hq20, hq3, by
    simp [traceGuard, traceGuardAt, hbR, hxR]⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.trace_guard_inactive_family
#print axioms CompactDualSpectrum.trace_guard_family
