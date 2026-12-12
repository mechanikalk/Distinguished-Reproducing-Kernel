import PrimeCompactKernel
import PrimeQuarterOrbit

/-!
# A shorter batch of shifted polynomial congruences

The kernel is read on the affine circle and both orientations of a
character are available. All runtime predicates are integer operations.
-/

namespace CompactDualSpectrum

open PrimeChart

/-- The inverse phase is the conjugate response at every mode. -/
theorem reciprocal_response {z : ℂ} (hz : ‖z‖ = 1) :
    modeResponse z⁻¹ = star (modeResponse z) := by
  have he : z⁻¹ = star z := by
    apply inv_eq_of_mul_eq_one_right
    change z * starRingEnd ℂ z = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [he, modeResponse_eq, modeResponse_eq]
  simp only [star_inv₀, star_pow, star_add, star_one, star_div₀, star_ofNat]

/-- Nonreturn on the compact circle is precisely the finite modular test. -/
theorem paired_modes_iff {n r : ℕ} (hn : 1 < n) (hr : 1 < r) (hc : n.Coprime r)
    {z : ℂ} (hz : IsPrimitiveRoot z r) :
    (∀ k : ℕ, 0 < k → k ≤ (aksBits n - 1) ^ 2 → ¬ r ∣ n ^ k - 1) ↔
    (∀ k : ℕ, 0 < k → k ≤ (aksBits n - 1) ^ 2 →
      modeResponse (z ^ (n ^ k)) ≠ modeResponse z ∧
      modeResponse (z⁻¹ ^ (n ^ k)) ≠ modeResponse z⁻¹) := by
  rw [← frequency_order_iff hn hr hc, kernel_order_iff hr hc hz]
  have hz1 := hz.norm'_eq_one (by omega)
  refine ⟨fun h k hk hb ↦ ⟨h k hk hb, ?_⟩, fun h k hk hb ↦ (h k hk hb).1⟩
  rw [inv_pow, reciprocal_response (by rw [norm_pow, hz1, one_pow]),
    reciprocal_response hz1]
  exact fun he ↦ h k hk hb (star_injective he)

/-- Shifts are numbered from one, so no test is spent on the identity at zero. -/
def pairedShifts (n r : ℕ) [NeZero r] : Bool :=
  (List.range (pairedCheckCount (aksBits n) r)).all (fun i ↦ aksCyclicTest n r (i + 1))

theorem pairedShifts_iff (n r : ℕ) [NeZero r] :
    pairedShifts n r = true ↔
      ∀ a : ℕ, 1 ≤ a → a ≤ pairedCheckCount (aksBits n) r → cyclicShiftLaw n r a := by
  simp only [pairedShifts, List.all_eq_true, List.mem_range, aksCyclicTest_iff, cyclicShiftLaw]
  constructor
  · intro h a ha hb
    simpa only [Nat.sub_add_cancel ha] using h (a - 1) (by omega)
  · exact fun h i hi ↦ h _ (by omega) hi

def pairedBound (n r : ℕ) := max r (pairedCheckCount (aksBits n) r ^ 2)

/-- Stop as soon as trial division already certifies the result. -/
def pairedStage (n r : ℕ) [NeZero r] : Bool :=
  aksTrial n (min (pairedBound n r) n.sqrt) &&
    (decide (n.sqrt ≤ pairedBound n r) || pairedShifts n r)

theorem pairedStage_iff_of_kernel {n r : ℕ} [NeZero r] (hn : 1 < n)
    (hL : 7 ≤ aksBits n) (hr : 1 < r) (hc : n.Coprime r)
    (hf : aksPowerFree n = true) {z : ℂ} (hz : IsPrimitiveRoot z r)
    (hm : ∀ k : ℕ, 0 < k → k ≤ (aksBits n - 1) ^ 2 →
      modeResponse (z ^ (n ^ k)) ≠ modeResponse z ∧
      modeResponse (z⁻¹ ^ (n ^ k)) ≠ modeResponse z⁻¹) :
    pairedStage n r = true ↔ n.Prime := by
  rw [pairedStage, Bool.and_eq_true, aksTrial_iff, Bool.or_eq_true, decide_eq_true_eq,
    pairedShifts_iff]
  constructor
  · rintro ⟨ht, hs⟩
    by_cases h : n.sqrt ≤ pairedBound n r
    · rw [min_eq_right h] at ht
      exact Nat.prime_def_le_sqrt.mpr ⟨hn, ht⟩
    rw [min_eq_left (le_of_not_ge h)] at ht
    have ho := (paired_modes_iff hn hr hc hz).mpr hm
    exact (prime_iff_paired_shifts (L := aksBits n) hn Nat.lt_log2_self (by omega)
      hr hc ho ht (fun _ hp hlt ↦ aksPowerFree_not_pow hp hlt hf)).mpr (hs.resolve_left h)
  · intro hp
    exact ⟨fun d hd hb ↦ (Nat.prime_def_le_sqrt.mp hp).2 d hd (hb.trans (min_le_right _ _)),
      Or.inr (fun a _ _ ↦ cyclicShiftLaw_of_prime hp r a)⟩

/-- A decision at any eligible modulus. -/
theorem pairedStage_iff {n r : ℕ} [NeZero r] (hn : 1 < n)
    (hL : 7 ≤ aksBits n) (hr : 1 < r) (hc : n.Coprime r)
    (hf : aksPowerFree n = true)
    (ho : ∀ k : ℕ, 0 < k → k ≤ (aksBits n - 1) ^ 2 → ¬ r ∣ n ^ k - 1) :
    pairedStage n r = true ↔ n.Prime := by
  have hz := Complex.isPrimitiveRoot_exp r (by omega)
  exact pairedStage_iff_of_kernel hn hL hr hc hf hz ((paired_modes_iff hn hr hc hz).mp ho)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.reciprocal_response
#print axioms CompactDualSpectrum.paired_modes_iff
#print axioms CompactDualSpectrum.pairedShifts_iff
#print axioms CompactDualSpectrum.pairedStage_iff_of_kernel
#print axioms CompactDualSpectrum.pairedStage_iff
