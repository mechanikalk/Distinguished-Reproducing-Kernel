import PrimeKummerDegree
import PrimeKummerOrbit
import PrimeKummerEuler
import PrimeKummerCompute
import PrimeGaussianDecision

/-!
# Deterministic primality decision with a one-shift Kummer branch

For the specified arithmetic progression, the Euler check at 3 supplies
a primitive mode at each prime divisor. The Kummer congruence at shift 1
then covers every required shift. Other inputs use the Gaussian decision.
-/

namespace CompactDualSpectrum

def kummerStage (n d : ℕ) [NeZero n] : Bool :=
  aksPowerFree n && (kummerPow n 3 ((n - 1) / 2) == n - 1) && kummerTest n d

/-- The one-shift branch works for any sufficiently large power of two dividing n - 1. -/
theorem kummerStage_iff {n d s : ℕ} [NeZero n] (hn : 1 < n) (h32 : 32 ≤ aksBits n)
    (hmod : n % 12 = 5) (hs : 0 < s) (hd : d = 2 ^ s)
    (hdeg : (aksBits n - 1) ^ 2 < 3 * d) (hdv : d ∣ n - 1) :
    kummerStage n d = true ↔ n.Prime := by
  have hd1 : 1 < d := hd.symm ▸ Nat.one_lt_pow hs.ne' (by decide : 1 < 2)
  rw [kummerStage, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, fun hp => ⟨⟨aksPowerFree_prime hp, kummer_three_prime hp hmod⟩,
    kummerTest_prime hp hd1⟩⟩
  rintro ⟨⟨hfree, hhalf⟩, ht⟩
  by_contra hcomp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hpow := aksPowerFree_not_pow hp ((Nat.not_prime_iff_minFac_lt hn).mp hcomp) hfree
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero d := ⟨by omega⟩
  let K := AlgebraicClosure (ZMod p)
  let w := kummerPow n 3 ((n - 1) / d)
  have hw : IsPrimitiveRoot (w : K) d :=
    kummer_root_of_half_pow hn hmod hs hd hdv hhalf hp hpn
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((3 : ℕ) : K) (NeZero.pos d)
  have hzpow : z ^ (n - 1) = (w : K) := by
    unfold w
    rw [kummerPow_red hpn, ← hz, ← pow_mul, Nat.mul_div_cancel' hdv]
  have hz0 : z ≠ 0 := by
    intro he
    exact hw.ne_zero (NeZero.ne d) (by rw [← hzpow, he, zero_pow (by omega)])
  have hstep : z ^ n = z * (w : K) := by
    rw [← hzpow, ← pow_succ', Nat.sub_add_cancel hn.le]
  obtain ⟨q, hq⟩ := Nat.minFac_dvd n
  refine kummer_orbit_contradiction hn h32 hdeg hp hq hpow 3 w hw hz0 hz hdv hstep ?_
  intro x hx
  exact kummerTest_eval hd1 hp hpn ht (x := x) (by simpa using hx)

/-- The fallback preserves a deterministic decision for every natural number. -/
def kummerPrime (n : ℕ) : Bool :=
  if h : 1 < n ∧ 32 ≤ aksBits n ∧ n % 12 = 5 ∧ kummerDegree n ∣ n - 1 then
    haveI : NeZero n := ⟨(Nat.zero_lt_of_lt h.1).ne'⟩
    kummerStage n (kummerDegree n)
  else gaussianPrime n

theorem kummerPrime_iff (n : ℕ) : kummerPrime n = true ↔ n.Prime := by
  unfold kummerPrime
  split
  · next h =>
    obtain ⟨hn, h32, hmod, hdv⟩ := h
    haveI : NeZero n := ⟨by omega⟩
    exact kummerStage_iff (s := kummerExponent n) hn h32 hmod (Nat.succ_pos _) rfl
      (kummerDegree_bounds h32).2.1 hdv
  · exact gaussianPrime_iff n

end CompactDualSpectrum

#print axioms CompactDualSpectrum.kummerStage_iff
#print axioms CompactDualSpectrum.kummerPrime_iff
