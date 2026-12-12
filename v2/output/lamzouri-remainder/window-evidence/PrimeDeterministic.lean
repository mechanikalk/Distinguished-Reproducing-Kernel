import PrimeOrderSearch
import PrimeFrequencyOrder
import PrimeCyclicCompute
import PrimeCyclicSoundness

/-!
A deterministic AKS variant with r shifts and a polynomial search limit.
Only the order scan, bounded trial division, integer power checks and
cyclic vector operations are used at runtime. The field and orbit used to
prove soundness do not occur in the executable definitions.
-/

namespace CompactDualSpectrum

/-- Test divisibility by the integers from 2 through b. -/
def aksTrial (n b : ℕ) : Bool :=
  (List.range (b - 1)).all fun j ↦ n % (j + 2) != 0

theorem aksTrial_iff (n b : ℕ) :
    aksTrial n b = true ↔ ∀ d : ℕ, 2 ≤ d → d ≤ b → ¬ d ∣ n := by
  simp only [aksTrial, List.all_eq_true, List.mem_range, bne_iff_ne, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h d hd hb
    simpa only [Nat.sub_add_cancel hd] using h (d - 2) (by omega)
  · exact fun h j hj ↦ h _ (by omega) (by omega)

/-- The only polynomial identities evaluated by the final stage. -/
def aksShifts (n r : ℕ) [NeZero r] : Bool :=
  (List.range r).all (fun a ↦ aksCyclicTest n r a)

theorem aksShifts_iff (n r : ℕ) [NeZero r] :
    aksShifts n r = true ↔ ∀ a < r, cyclicShiftLaw n r a := by
  simp only [aksShifts, List.all_eq_true, List.mem_range, aksCyclicTest_iff, cyclicShiftLaw]

/-- Trial division stops at the smaller of r and the integer square root.
All following work can be skipped if the trial bound already suffices. -/
def aksStage (n r : ℕ) [NeZero r] : Bool :=
  aksTrial n (min r n.sqrt) && (decide (n.sqrt ≤ r) || aksShifts n r)

/-- The search finds an auxiliary order above the threshold for every input
greater than one, without any primality or trial-division hypothesis. -/
theorem aks_order_gt {n : ℕ} (hn : 1 < n) :
    aksThreshold n < orderOf (n : ZMod (aksOrder n)) := by
  obtain ⟨hr, _, hc, ho⟩ := aksOrder_spec hn
  exact frequency_order_gt hn hr hc ho

theorem aksStage_iff {n r : ℕ} [NeZero r] (hn : 1 < n) (hr : 1 < r)
    (hf : aksPowerFree n = true)
    (hord : ∀ k : ℕ, 0 < k → k ≤ aksThreshold n → ¬ r ∣ n ^ k - 1) :
    aksStage n r = true ↔ n.Prime := by
  rw [aksStage, Bool.and_eq_true, aksTrial_iff, Bool.or_eq_true, decide_eq_true_eq, aksShifts_iff]
  constructor
  · rintro ⟨ht, h⟩
    by_cases hs : n.sqrt ≤ r
    · rw [min_eq_right hs] at ht
      exact Nat.prime_def_le_sqrt.mpr ⟨hn, ht⟩
    rw [min_eq_left (le_of_not_ge hs)] at ht
    exact (prime_iff_cyclic_shifts hn (aks_bits_bound n) hr ht hord
      (fun _ hp hlt ↦ aksPowerFree_not_pow hp hlt hf)).mpr (h.resolve_left hs)
  · intro hp
    refine ⟨fun d hd hb ↦ (Nat.prime_def_le_sqrt.mp hp).2 d hd (le_trans hb (min_le_right _ _)),
      Or.inr (fun a _ ↦ cyclicShiftLaw_of_prime hp r a)⟩

/-- Standalone total test, including 0 and 1. All loop bounds are determined
by the bit length or by a modulus below the proved search bound. -/
def aksPrime (n : ℕ) : Bool :=
  if hn : 1 < n then
    let r := aksOrder n
    haveI : NeZero r := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (aksOrder_spec hn).1)⟩
    aksPowerFree n && aksStage n r
  else false

theorem aksPrime_iff (n : ℕ) : aksPrime n = true ↔ n.Prime := by
  unfold aksPrime
  split
  · next hn =>
    obtain ⟨hr, _, _, hord⟩ := aksOrder_spec hn
    haveI : NeZero (aksOrder n) := ⟨by omega⟩
    rw [Bool.and_eq_true]
    constructor
    · exact fun ⟨hf, ht⟩ ↦ (aksStage_iff hn hr hf hord).mp ht
    · intro hp
      exact ⟨aksPowerFree_prime hp, (aksStage_iff hn hr (aksPowerFree_prime hp) hord).mpr hp⟩
  · next hn => exact iff_of_false (by decide) (fun hp ↦ hn hp.one_lt)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.aksTrial_iff
#print axioms CompactDualSpectrum.aksShifts_iff
#print axioms CompactDualSpectrum.aks_order_gt
#print axioms CompactDualSpectrum.aksStage_iff
#print axioms CompactDualSpectrum.aksPrime_iff
