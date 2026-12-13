import PrimeTraceBranch
import PrimeTraceRelations
import PrimeModeDecision

/-!
# Matched 32-bit cases and a strict gain from using both seeds

All four inputs have the same four signs, bit length and class modulo 144.
The older mode attempt returns none. The last two cases need larger factors.
-/

namespace CompactDualSpectrum

open GridComparison

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def traceFourNegative (n : ℕ) : Prop :=
  jacobiSym (bR - 2) n = -1 ∧ jacobiSym (bR + 2) n = -1 ∧
  jacobiSym ((xR : ℤ) - 2) n = -1 ∧ jacobiSym ((xR : ℤ) + 2) n = -1

theorem traceCases_matched :
    ∀ n ∈ ([2152111001, 2158645721, 2147509337, 2149105433] : List ℕ),
      aksBits n = 32 ∧ n % 144 = 41 ∧ traceFourNegative n ∧ modeAttempt n = none := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;>
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
    norm_num [traceFourNegative, bR, xR]

def jointGain (n : ℕ) : Bool :=
  let qs := traceSmallFactors n
  let r := qs.prod
  let xy := traceProjection n (n-1) r
  !traceOrderCheck n xy.1 r qs && !traceOrderCheck n xy.2 r qs &&
    traceJointCheck n xy.1 xy.2 r qs && decide (n.sqrt + 1 < r)

theorem jointGain_prime {n : ℕ} (hn : 1 < n) (h : jointGain n = true) :
    traceQuick n = true ∧ n.Prime := by
  simp only [jointGain, Bool.and_eq_true, decide_eq_true_eq] at h
  have ht : traceQuick n = true := by
    simp [traceQuick, hn, traceIndicesCheck, h.2, h.1.2]
  exact ⟨ht, traceQuick_prime ht⟩

theorem traceCases_joint :
    jointGain 2152111001 = true ∧ jointGain 2158645721 = true := by
  constructor <;> decide +kernel

theorem traceCases_short :
    (traceSmallFactors 2147509337).prod = 2632 ∧
    (traceSmallFactors 2147509339).prod = 78 ∧
    traceQuick 2147509337 = false := by
  refine ⟨by decide +kernel, by decide +kernel, traceQuick_short ?_ ?_⟩ <;> decide +kernel

/-- A period k below threshold precludes every individually sufficient
order after any finite harmonic chain, even with other factorizations. -/
theorem short_chain {p k : ℕ} (hp : p.Prime) (x : ZMod p)
    (hk : 0 < k) (hs : k ≤ p.sqrt + 1) (hx : traceFast x k = 2)
    (ks : List ℕ) (r : ℕ) (qs : List ℕ) (hr : p.sqrt + 1 < r)
    (hq : ∀ q ∈ qs, Nat.Prime q) :
    traceOrderCheck p (ks.foldl traceFast x).val r qs = false := by
  haveI : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let φ := algebraMap (ZMod p) K
  obtain ⟨z, hz, he⟩ := gaussianPair_exists (φ x)
  have hzpow : z ^ k = 1 := by
    rw [← trace_pair_two_iff hz, he, ← traceFast_map, hx, map_ofNat]
  have hel (ys : List ℕ) (a : ZMod p) :
      φ (ys.foldl traceFast a) = ys.foldl traceFast (φ a) := by
    induction ys generalizing a with
    | nil => rfl
    | cons i ys ih => rw [List.foldl_cons, List.foldl_cons, ih, traceFast_map]
  have hval : gaussianPair (z ^ ks.prod) = ((ks.foldl traceFast x).val : K) := by
    rw [← traceFast_foldl_pair hz, he, ← hel, ← map_natCast φ, ZMod.natCast_zmod_val]
  by_contra! h
  have ht := traceOrderCheck_exact (by omega : 0 < r) hq (Bool.eq_true_of_not_eq_false h)
    (dvd_refl p) (pow_ne_zero _ hz) hval
  have hd : orderOf (z ^ ks.prod) ∣ k := by
    rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, mul_comm, pow_mul, hzpow, one_pow]
  have := Nat.le_of_dvd hk hd
  omega

/-- At the projected frequency the orders divide 10472 and 7480.
No further composition on either projected seed alone can reach the
required size. Their joint certificate at 52360 succeeds. -/
theorem traceCases_strict :
    Nat.Prime 2158645721 ∧ (traceSmallFactors 2158645721).prod = 52360 ∧
    ∀ a ∈ [ (traceProjection 2158645721 2158645720 52360).1,
             (traceProjection 2158645721 2158645720 52360).2 ],
    ∀ (ks : List ℕ) (r : ℕ) (qs : List ℕ), Nat.sqrt 2158645721 + 1 < r →
      (∀ q ∈ qs, Nat.Prime q) →
      traceOrderCheck 2158645721 (ks.foldl traceFast (a : ZMod 2158645721)).val r qs = false := by
  have hp := (jointGain_prime (by decide +kernel) traceCases_joint.2).2
  refine ⟨hp, by decide +kernel, ?_⟩
  simp only [List.forall_mem_cons]
  exact ⟨short_chain (k := 10472) hp _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    short_chain (k := 7480) hp _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceCases_matched
#print axioms CompactDualSpectrum.jointGain_prime
#print axioms CompactDualSpectrum.traceCases_joint
#print axioms CompactDualSpectrum.traceCases_short
#print axioms CompactDualSpectrum.short_chain
#print axioms CompactDualSpectrum.traceCases_strict
