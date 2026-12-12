import PrimePeriodFourier
import PrimePeriodOrbit
import PrimePeriodCompute

/-!
Pair the frequencies a and -a. Their Gaussian periods identify exactly
equal squares modulo the prime conductor r = 2d+1. The compact response
with multiplier n² must avoid return through d-1. Fermat supplies the
return at d. The search uses only integer arithmetic.
-/

namespace CompactDualSpectrum
open PrimeChart

theorem compact_pair_iff {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    gaussianPair z = gaussianPair w ↔
    modeResponse z = modeResponse w ∨ modeResponse z = star (modeResponse w) := by
  have zn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have wn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  rw [gaussianPair_eq_iff zn wn, ← reciprocal_response hw,
    modeResponse_inj hz hw, modeResponse_inj hz (by rw [norm_inv, hw, inv_one])]
  exact or_congr Iff.rfl ⟨fun h => eq_inv_of_mul_eq_one_left h,
    fun h => by rw [h, inv_mul_cancel₀ wn]⟩

def gaussianEligible (n d : ℕ) : Bool :=
  let r := 2 * d + 1
  decide (0 < d ∧ (aksBits n - 1) ^ 2 < 3 * d) &&
    aksTrial r r.sqrt && passesAt (n ^ 2) (d - 1) r

theorem gaussianEligible_spec {n d : ℕ} (hn : 1 < n) (he : gaussianEligible n d = true) :
    0 < d ∧ (aksBits n - 1) ^ 2 < 3 * d ∧ (2 * d + 1).Prime ∧
    (n ^ 2).Coprime (2 * d + 1) ∧ ∀ z : ℂ, IsPrimitiveRoot z (2 * d + 1) →
      ∀ k : ℕ, 0 < k → k ≤ d - 1 →
        modeResponse (z ^ ((n ^ 2) ^ k)) ≠ modeResponse z := by
  simp only [gaussianEligible, Bool.and_eq_true, decide_eq_true_eq, aksTrial_iff] at he
  obtain ⟨⟨⟨hd, hdeg⟩, ht⟩, hs⟩ := he
  have hr : (2 * d + 1).Prime := Nat.prime_def_le_sqrt.mpr ⟨by omega, ht⟩
  have hn2 := Nat.one_lt_pow (by decide : 2 ≠ 0) hn
  obtain ⟨hc, ho⟩ := (passesAt_spec hn2 hr.one_lt (d - 1)).mp hs
  exact ⟨hd, hdeg, hr, hc, fun _ hz =>
    (kernel_order_iff hr.one_lt hc hz).mp ((frequency_order_iff hn2 hr.one_lt hc).mpr ho)⟩

theorem gaussian_order_of_kernel {n d : ℕ} (hr : (2 * d + 1).Prime)
    (hc : (n ^ 2).Coprime (2 * d + 1)) {z : ℂ} (hz : IsPrimitiveRoot z (2 * d + 1))
    (hk : ∀ k : ℕ, 0 < k → k ≤ d - 1 → modeResponse (z ^ ((n ^ 2) ^ k)) ≠ modeResponse z) :
    orderOf ((n : ZMod (2 * d + 1)) ^ 2) = d := by
  haveI : Fact (2 * d + 1).Prime := ⟨hr⟩
  have hgt := (kernel_order_iff hr.one_lt hc hz).mpr hk
  rw [Nat.cast_pow] at hgt
  have hu : (n : ZMod (2 * d + 1)) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime n _).mpr (hc.of_dvd_left (dvd_pow_self n (by decide)))).ne_zero
  have hd : 0 < d := by have := hr.one_lt; omega
  have hpow : ((n : ZMod (2 * d + 1)) ^ 2) ^ d = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hu
  exact le_antisymm (orderOf_le_of_pow_eq_one hd hpow) (by omega)

/-- This concrete algebra also checks the zero shift, since the input
does not include a pre-certified Frobenius identity. -/
def gaussianBatch (n d : ℕ) :=
  (List.range (periodChecks (aksBits n) d)).all (periodTest n d)

theorem gaussianBatch_prime {n : ℕ} (hp : n.Prime) (d : ℕ) : gaussianBatch n d = true := by
  rw [gaussianBatch, List.all_eq_true]
  exact fun a _ => periodTest_prime hp d a

theorem gaussianBatch_iff {n d : ℕ} (hn : 1 < n) (h32 : 32 ≤ aksBits n)
    (he : gaussianEligible n d = true)
    (hfree : aksPowerFree n = true)
    (hsmall : ∀ x : ℕ, 2 ≤ x → x ≤ d → ¬ x ∣ n) :
    gaussianBatch n d = true ↔ n.Prime := by
  refine ⟨fun h => ?_, fun hp => gaussianBatch_prime hp d⟩
  by_contra hcomp
  obtain ⟨hd, hdeg, hr, hc, hk⟩ := gaussianEligible_spec hn he
  haveI : NeZero d := ⟨hd.ne'⟩
  have hw := Complex.isPrimitiveRoot_exp (2 * d + 1) hr.ne_zero
  have ho := gaussian_order_of_kernel hr hc hw (hk _ hw)
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have hdv : p ∣ n := Nat.minFac_dvd n
  have hmin : d < p := lt_of_not_ge (fun hle => hsmall p hp.two_le hle hdv)
  have hpr : p.Coprime (2 * d + 1) := hc.of_dvd_left (dvd_pow hdv (by decide))
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero ((2 * d + 1 : ℕ) : ZMod p) := ⟨by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp hpr⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod p))
    (2 * d + 1)
  obtain ⟨t, ht⟩ := periodPoint_translate hr ho hz hpr
  obtain ⟨q, hq⟩ := hdv
  have hpow := aksPowerFree_not_pow hp ((Nat.not_prime_iff_minFac_lt hn).mp hcomp) hfree
  refine period_orbit_contradiction hn h32 hdeg hp hq hpow hmin _
    (periodPoint_injective hr ho hz) t ?_ ?_
  · intro i
    rw [← ht i, periodPoint, gaussianPair, gaussianPair, add_pow_char, inv_pow]
  · intro a ha i
    rw [gaussianBatch, List.all_eq_true] at h
    have hw' : (z ^ (n ^ i.val)) ^ (2 * d + 1) = 1 := by
      rw [pow_right_comm, hz.pow_eq_one, one_pow]
    rw [← periodPoint_step hr ho hz i]
    exact periodTest_eval hp (Nat.minFac_dvd n) (h a (List.mem_range.mpr ha)) hw'

end CompactDualSpectrum

#print axioms CompactDualSpectrum.compact_pair_iff
#print axioms CompactDualSpectrum.gaussianEligible_spec
#print axioms CompactDualSpectrum.gaussian_order_of_kernel
#print axioms CompactDualSpectrum.gaussianBatch_prime
#print axioms CompactDualSpectrum.gaussianBatch_iff
