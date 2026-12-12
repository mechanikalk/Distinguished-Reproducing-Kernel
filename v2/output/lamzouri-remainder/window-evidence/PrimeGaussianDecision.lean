import PrimeGaussianKernel
import PrimePeriodReplacement
import PrimePaired

/-!
# A deterministic decision for general inputs

Look for a single conductor with subgroup {1,-1}. This search has a
fixed polynomial cutoff. The verified cyclic test supplies a fallback
when no such conductor is found. The generic Step 6 replacement in
PrimePeriodReplacement applies independently of this choice of search.
-/

namespace CompactDualSpectrum

def gaussianStart (n : ℕ) := (aksBits n - 1) ^ 2 / 3 + 1

def gaussianChoice (n : ℕ) : Option ℕ :=
  (List.range' (gaussianStart n) (gaussianStart n)).find? (gaussianEligible n)

theorem gaussianChoice_spec {n d : ℕ} (h : gaussianChoice n = some d) :
    gaussianEligible n d = true ∧ gaussianStart n ≤ d ∧ d < 2 * gaussianStart n := by
  have hm := List.mem_of_find?_eq_some h
  rw [List.mem_range'_1] at hm
  exact ⟨List.find?_some h, hm.1, by omega⟩

def gaussianStage (n d : ℕ) :=
  aksTrial n (min d n.sqrt) && (decide (n.sqrt ≤ d) || gaussianBatch n d)

theorem gaussianStage_iff {n d : ℕ} (hn : 1 < n) (h32 : 32 ≤ aksBits n)
    (he : gaussianEligible n d = true) (hf : aksPowerFree n = true) :
    gaussianStage n d = true ↔ n.Prime := by
  rw [gaussianStage, Bool.and_eq_true, aksTrial_iff, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨ht, hs⟩
    by_cases h : n.sqrt ≤ d
    · rw [min_eq_right h] at ht
      exact Nat.prime_def_le_sqrt.mpr ⟨hn, ht⟩
    rw [min_eq_left (le_of_not_ge h)] at ht
    exact (gaussianBatch_iff hn h32 he hf ht).mp (hs.resolve_left h)
  · intro hp
    exact ⟨fun x hx hle => (Nat.prime_def_le_sqrt.mp hp).2 x hx (hle.trans (min_le_right _ _)),
      Or.inr (gaussianBatch_prime hp d)⟩

/-- The Gaussian path itself, without the optional small-input shortcut. -/
def gaussianCore (n : ℕ) : Bool :=
  if 1 < n ∧ 32 ≤ aksBits n then
    aksPowerFree n &&
      match gaussianChoice n with
      | some d => gaussianStage n d
      | none => pairedPrime n
  else pairedPrime n

theorem gaussianCore_iff (n : ℕ) : gaussianCore n = true ↔ n.Prime := by
  unfold gaussianCore
  split
  · next h =>
    rw [Bool.and_eq_true]
    split
    · next d hd =>
      have he := (gaussianChoice_spec hd).1
      exact ⟨fun ⟨hf, hs⟩ => (gaussianStage_iff h.1 h.2 he hf).mp hs,
        fun hp => ⟨aksPowerFree_prime hp,
          (gaussianStage_iff h.1 h.2 he (aksPowerFree_prime hp)).mpr hp⟩⟩
    · rw [pairedPrime_iff]
      exact and_iff_right_of_imp aksPowerFree_prime
  · exact pairedPrime_iff n

/-- Cheap rejections first. When the input length allows a full trial
sweep within L⁴ candidates, bypass the more expensive algebra. -/
def gaussianPrime (n : ℕ) : Bool :=
  if n < 2 then false
  else aksFastPass n && pairedEarly n &&
    (if n.sqrt ≤ aksBits n ^ 4 then aksTrial n n.sqrt else gaussianCore n)

theorem gaussianPrime_iff (n : ℕ) : gaussianPrime n = true ↔ n.Prime := by
  unfold gaussianPrime
  split
  · next h => exact iff_of_false (by decide) (fun hp => h.not_ge hp.two_le)
  · next h =>
    have ht : aksTrial n n.sqrt = true ↔ n.Prime := by
      rw [aksTrial_iff, Nat.prime_def_le_sqrt, and_iff_right (le_of_not_gt h)]
    rw [Bool.and_eq_true, Bool.and_eq_true]
    split <;> simp only [ht, gaussianCore_iff] <;>
      exact and_iff_right_of_imp (fun hp => ⟨aksFastPass_prime hp, pairedEarly_prime hp⟩)

def gaussianPrimeInt (z : ℤ) := gaussianPrime z.toNat

theorem gaussianPrimeInt_iff (z : ℤ) :
    gaussianPrimeInt z = true ↔ ∃ p : ℕ, p.Prime ∧ z = (p : ℤ) := by
  rw [gaussianPrimeInt, gaussianPrime_iff, ← pairedPrimeInt_iff, pairedPrimeInt, pairedPrime_iff]

/-- The concrete zero-inclusive batch has the same two-thirds upper
bound against the reference count at the chosen degree. -/
theorem gaussianChoice_count {n d : ℕ} (hn : 1 < n) (h32 : 32 ≤ aksBits n)
    (hs : gaussianChoice n = some d) :
    3 * periodChecks (aksBits n) d ≤ 2 * lpChecks n d :=
  period_checks_le_two_thirds h32 (gaussianEligible_spec hn (gaussianChoice_spec hs).1).2.1

end CompactDualSpectrum

#print axioms CompactDualSpectrum.gaussianChoice_spec
#print axioms CompactDualSpectrum.gaussianStage_iff
#print axioms CompactDualSpectrum.gaussianCore_iff
#print axioms CompactDualSpectrum.gaussianPrime_iff
#print axioms CompactDualSpectrum.gaussianPrimeInt_iff
#print axioms CompactDualSpectrum.gaussianChoice_count
