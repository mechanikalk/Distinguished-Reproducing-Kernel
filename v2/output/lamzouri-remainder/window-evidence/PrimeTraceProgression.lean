import PrimeHarmonicP256
import PrimeCubicLimits
import PrimeModeDecision
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree

/-!
# Fixed Jacobi signs on primes and squarefree semiprimes

For a fixed integer a, the Jacobi symbol at odd denominators has period
4|a|. A common multiple of these periods and 36 preserves a finite list
of signs along with the obstruction to the cubic and Kummer certificates.
The P-256 specialization uses the four integer offsets of x(G) and b.
It makes no claim about a curve point after changing the modulus.
-/

namespace CompactDualSpectrum.GridComparison

/-- Any fixed finite list of numerators coprime to the reference modulus
has identical Jacobi values on arbitrarily large primes and products of
two distinct primes, all in the same residue class modulo 36. -/
theorem trace_signs_prime_semiprime {r : ℕ} (hr : r % 36 = 31)
    (S : Finset ℤ) (hS : ∀ a ∈ S, r.Coprime a.natAbs) (bound : ℕ) :
    ∃ p q : ℕ, bound < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      Squarefree (p * q) ∧ ¬ (p * q).Prime ∧ p % 36 = 31 ∧ (p * q) % 36 = 31 ∧
      (∀ a ∈ S, jacobiSym a p = jacobiSym a r) ∧
      (∀ a ∈ S, jacobiSym a (p * q) = jacobiSym a r) := by
  let M := 36 * ∏ a ∈ S, a.natAbs
  have h36 : r.Coprime 36 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hr]
    decide
  have hc : r.Coprime M :=
    Nat.coprime_mul_iff_right.mpr ⟨h36, Nat.coprime_prod_right_iff.mpr hS⟩
  have hM : M ≠ 0 := by
    intro he
    rw [he, Nat.coprime_zero_right] at hc
    omega
  have keep (n : ℕ) (h : n ≡ r [MOD M]) :
      n % 36 = 31 ∧ ∀ a ∈ S, jacobiSym a n = jacobiSym a r := by
    have hn : n % 36 = 31 := Eq.trans (h.of_dvd (dvd_mul_right 36 _)) hr
    refine ⟨hn, fun a ha ↦ ?_⟩
    have hd : 4 * a.natAbs ∣ M :=
      Nat.mul_dvd_mul (by decide : 4 ∣ 36) (Finset.dvd_prod_of_mem Int.natAbs ha)
    rw [jacobiSym.mod_right a (Nat.odd_iff.mpr (by omega : n % 2 = 1)),
      jacobiSym.mod_right a (Nat.odd_iff.mpr (by omega : r % 2 = 1))]
    exact congrArg (jacobiSym a) (h.of_dvd hd)
  obtain ⟨p, hpb, hp, hpM⟩ := Nat.forall_exists_prime_gt_and_modEq bound hM hc
  obtain ⟨q, hpq, hq, hqM⟩ := Nat.forall_exists_prime_gt_and_modEq p hM (Nat.coprime_one_left M)
  have hpqM : p * q ≡ r [MOD M] := by simpa using hpM.mul hqM
  have hsq : Squarefree (p * q) := Nat.squarefree_mul_iff.mpr
    ⟨(Nat.coprime_primes hp hq).mpr hpq.ne, (Nat.prime_iff.mp hp).squarefree,
      (Nat.prime_iff.mp hq).squarefree⟩
  exact ⟨p, q, hpb, hpq, hp, hq, hsq, Nat.not_prime_mul hp.ne_one hq.ne_one,
    (keep _ hpM).1, (keep _ hpqM).1, (keep _ hpM).2, (keep _ hpqM).2⟩

private def offsets : Finset ℤ := {(xR : ℤ) - 2, (xR : ℤ) + 2, bR - 2, bR + 2}

private theorem offsets_coprime (a : ℤ) (ha : a ∈ offsets) : pR.Coprime a.natAbs := by
  simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem keep_offsets {n : ℕ} (h : ∀ a ∈ offsets, jacobiSym a n = jacobiSym a pR) :
    jacobiSym ((xR : ℤ) - 2) n = -1 ∧ jacobiSym ((xR : ℤ) + 2) n = -1 ∧
    jacobiSym (bR - 2) n = -1 ∧ jacobiSym (bR + 2) n = -1 := by
  exact ⟨(h _ (by simp [offsets])).trans p256_generator_symbols.1,
    (h _ (by simp [offsets])).trans p256_generator_symbols.2,
    (h _ (by simp [offsets])).trans p256_critical_symbols.1,
    (h _ (by simp [offsets])).trans p256_critical_symbols.2⟩

/-- The four negative signs also occur on squarefree composite inputs
whose two prime factors both exceed the requested bound. -/
theorem p256_matching_semiprimes (bound : ℕ) :
    ∃ p q : ℕ, bound < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ Squarefree (p * q) ∧
      ¬ (p * q).Prime ∧ (p * q) % 36 = 31 ∧
      jacobiSym ((xR : ℤ) - 2) (p * q) = -1 ∧ jacobiSym ((xR : ℤ) + 2) (p * q) = -1 ∧
      jacobiSym (bR - 2) (p * q) = -1 ∧ jacobiSym (bR + 2) (p * q) = -1 := by
  obtain ⟨p, q, hb, hlt, hp, hq, hs, hn, _, hm, _, hj⟩ :=
    trace_signs_prime_semiprime (r := pR) (by decide) offsets offsets_coprime bound
  exact ⟨p, q, hb, hlt, hp, hq, hs, hn, hm, keep_offsets hj⟩

/-- The four negative signs persist on primes where every cubic seed
fails and the Kummer degree does not divide the predecessor. -/
theorem p256_matching_unbounded (bound : ℕ) :
    ∃ p : ℕ, bound < p ∧ p.Prime ∧ p % 36 = 31 ∧
      jacobiSym ((xR : ℤ) - 2) p = -1 ∧ jacobiSym ((xR : ℤ) + 2) p = -1 ∧
      jacobiSym (bR - 2) p = -1 ∧ jacobiSym (bR + 2) p = -1 ∧
      (∀ x, cubicScreen p x = none) ∧ ¬ kummerDegree p ∣ p - 1 ∧ modeAttempt p = none := by
  obtain ⟨p, _, hb, _, hp, _, _, _, hr, _, hj, _⟩ :=
    trace_signs_prime_semiprime (r := pR) (by decide) offsets offsets_coprime (max bound (2 ^ 31))
  obtain ⟨h₁, h₂, h₃, h₄⟩ := keep_offsets hj
  have hbig : 2 ^ 31 < p := (le_max_right _ _).trans_lt hb
  have hlog := (Nat.le_log2 hp.ne_zero).mpr hbig.le
  have h32 : 32 ≤ aksBits p := Nat.succ_le_succ hlog
  have hd : ¬ kummerDegree p ∣ p - 1 := by
    have hsq := Nat.pow_le_pow_left (show 31 ≤ aksBits p - 1 by omega) 2
    have hexp : 2 ≤ kummerExponent p := by
      have hlo : 2 ^ 1 ≤ (aksBits p - 1) ^ 2 / 3 := by omega
      exact Nat.succ_le_succ ((Nat.le_log2 (by omega)).mpr hlo)
    have h4 : 4 ∣ kummerDegree p := pow_dvd_pow 2 hexp
    intro he
    have h := h4.trans he
    omega
  have hc (x : ℕ) : cubicScreen p x = none := by
    apply cubicScreen_none hp
    intro a k hs
    have hsqrt : 2 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
    apply cubicMode_ne_of_no_nine hp (by omega) (by omega) (by omega)
    by_contra! hk
    rw [show k = 0 by omega] at hs
    omega
  exact ⟨p, (le_max_left _ _).trans_lt hb, hp, hr, h₁, h₂, h₃, h₄, hc, hd,
    by simp [modeAttempt, hc, hd]⟩

end CompactDualSpectrum.GridComparison

#print axioms CompactDualSpectrum.GridComparison.trace_signs_prime_semiprime
#print axioms CompactDualSpectrum.GridComparison.p256_matching_semiprimes
#print axioms CompactDualSpectrum.GridComparison.p256_matching_unbounded
