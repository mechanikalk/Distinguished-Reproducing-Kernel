import PrimeTraceDescent
import PrimeTraceGuard
import PrimeTraceRecursion
import PrimeModeDecision

/-!
# Deterministic decisions

The bounded recursive attempt uses only the two fixed seeds. If it is
inconclusive, there is a complete recursive harmonic decision. This last
step searches arbitrary seeds and factors the whole predecessor.
-/

namespace CompactDualSpectrum

/-- A bounded filter and a one-sided proof search. -/
def traceAttempt (n : ℕ) : Option Bool :=
  if n < 5 then some (decide (n = 2 ∨ n = 3))
  else if n % 2 = 0 then some false
  else if !traceGuard n then some false
  else if traceAuto n then some true
  else none

theorem traceAttempt_sound {n : ℕ} {b : Bool} (h : traceAttempt n = some b) :
    b = true ↔ n.Prime := by
  unfold traceAttempt at h
  split at h
  · next hn =>
    obtain rfl := Option.some.inj h
    interval_cases n <;> decide
  · next hn =>
    split at h
    · next he =>
      obtain rfl := Option.some.inj h
      have hc : ¬ n.Prime := by
        intro hp
        have := hp.eq_two_or_odd.resolve_left (by omega)
        omega
      simp [hc]
    · split at h
      · next hg =>
        obtain rfl := Option.some.inj h
        have hc : ¬ n.Prime := by
          intro hp
          simp [traceGuard_prime hp] at hg
        simp [hc]
      · split at h
        · next ha =>
          obtain rfl := Option.some.inj h
          simp [traceAuto_prime ha]
        · contradiction

/-- The cubic and Kummer screens from the earlier project get a chance
only if the trace attempt fails. Neither calls the Gaussian decision. -/
def traceCombined (n : ℕ) : Option Bool :=
  match traceAttempt n with
  | some b => some b
  | none => modeAttempt n

theorem traceCombined_sound {n : ℕ} {b : Bool} (h : traceCombined n = some b) :
    b = true ↔ n.Prime := by
  unfold traceCombined at h
  split at h
  · next h' => exact traceAttempt_sound (h'.trans h)
  · exact modeAttempt_sound h

def traceHarmonicPrime (n : ℕ) : Bool :=
  match traceCombined n with
  | some b => b
  | none => traceRecursivePrime n

theorem traceHarmonicPrime_iff (n : ℕ) : traceHarmonicPrime n = true ↔ n.Prime := by
  unfold traceHarmonicPrime
  split
  · next h => exact traceCombined_sound h
  · exact traceRecursivePrime_iff n

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceAttempt_sound
#print axioms CompactDualSpectrum.traceCombined_sound
#print axioms CompactDualSpectrum.traceHarmonicPrime_iff
