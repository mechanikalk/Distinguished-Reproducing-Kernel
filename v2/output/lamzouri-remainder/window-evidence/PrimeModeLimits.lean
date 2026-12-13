import PrimeModeDecision
import PrimeCubicLimits

/-!
# Unbounded fallback inputs

Large primes in the progression 7 modulo 36 force the implementation
to continue to the general test. This concerns the two particular
certificates, not a complexity lower bound for other algorithms.
-/

namespace CompactDualSpectrum

theorem modeAttempt_unbounded_fallback (bound : ℕ) :
    ∃ n : ℕ, bound < n ∧ n.Prime ∧ (∀ x, cubicScreen n x = none) ∧
      modeAttempt n = none ∧ modePrime n = gaussianPrime n := by
  obtain ⟨n, hn, hp, _, hd, hc⟩ := cubic_kummer_misses_primes bound
  have he (x : ℕ) := cubicScreen_none hp x hc
  have ha : modeAttempt n = none := by simp [modeAttempt, he, hd]
  exact ⟨n, hn, hp, he, ha, by simp [modePrime, ha]⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.modeAttempt_unbounded_fallback
