import PrimeCubicScreen
import PrimeKummerDecision
import PrimeKummerPowers

/-!
# Deterministic decision with two early exits

First check a single reciprocal cubic orbit. If needed, the one-shift
Kummer branch uses capped powers throughout its perfect-power check.
The Option return type makes all calls to the general fallback explicit.
-/

namespace CompactDualSpectrum

def modeAttempt (n : ℕ) : Option Bool :=
  match cubicScreen n 3 with
  | some b => some b
  | none =>
    if h : 1 < n ∧ 32 ≤ aksBits n ∧ n % 12 = 5 ∧ kummerDegree n ∣ n - 1 then
      letI : NeZero n := ⟨(Nat.zero_lt_of_lt h.1).ne'⟩
      some ((kummerPowerFree n).1 && (kummerPow n 3 ((n-1)/2) == n-1) &&
        kummerTest n (kummerDegree n))
    else none

theorem modeAttempt_sound {n : ℕ} {b : Bool} (h : modeAttempt n = some b) :
    b = true ↔ n.Prime := by
  unfold modeAttempt at h
  split at h
  · next v hv =>
    obtain rfl := Option.some.inj h
    exact cubicScreen_sound hv
  · split at h
    · next he =>
      obtain rfl := Option.some.inj h
      rw [kummerPowerFree_eq]
      haveI : NeZero n := ⟨(Nat.zero_lt_of_lt he.1).ne'⟩
      exact kummerStage_iff (s := kummerExponent n) he.1 he.2.1 he.2.2.1 (Nat.succ_pos _) rfl
        (kummerDegree_bounds he.2.1).2.1 he.2.2.2
    · contradiction

theorem modeAttempt_complete {n : ℕ} (hn : 1 < n) (h32 : 32 ≤ aksBits n)
    (hm : n % 12 = 5) (hd : kummerDegree n ∣ n - 1) :
    ∃ b : Bool, modeAttempt n = some b ∧ (b = true ↔ n.Prime) := by
  suffices h : ∃ b, modeAttempt n = some b by
    obtain ⟨b, hb⟩ := h
    exact ⟨b, hb, modeAttempt_sound hb⟩
  unfold modeAttempt
  split
  · exact ⟨_, rfl⟩
  · rw [dif_pos ⟨hn, h32, hm, hd⟩]
    exact ⟨_, rfl⟩

/-- Total decision. The final branch can require a full period or AKS batch. -/
def modePrime (n : ℕ) : Bool :=
  match modeAttempt n with
  | some b => b
  | none => gaussianPrime n

theorem modePrime_iff (n : ℕ) : modePrime n = true ↔ n.Prime := by
  unfold modePrime
  split
  · next h => exact modeAttempt_sound h
  · exact gaussianPrime_iff n

end CompactDualSpectrum

#print axioms CompactDualSpectrum.modeAttempt_sound
#print axioms CompactDualSpectrum.modeAttempt_complete
#print axioms CompactDualSpectrum.modePrime_iff
