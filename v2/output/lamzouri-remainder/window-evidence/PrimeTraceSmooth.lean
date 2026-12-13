import PrimeTraceOrder

/-!
# Extracting small prime powers from the harmonic index n - 1

With L input bits, try divisors through L². Each failed divisibility test
increases the trial divisor, and each success drops the logarithm of the
remainder by at least one. The explicit L² + L steps therefore exhaust
all eligible factors, including their multiplicities.
-/

namespace CompactDualSpectrum

private def traceFactorStrip (B : ℕ) : ℕ → ℕ → ℕ → List ℕ × ℕ
  | 0, _, m => ([], m)
  | fuel + 1, d, m =>
    if d ≤ B ∧ 1 < m then
      if d ∣ m then
        let rest := traceFactorStrip B fuel d (m / d)
        (d :: rest.1, rest.2)
      else traceFactorStrip B fuel (d + 1) m
    else ([], m)

private theorem traceFactorStrip_spec (B fuel d m : ℕ) (hm : 0 < m) (hd : 2 ≤ d)
    (hf : B + 1 - d + m.log2 ≤ fuel)
    (hclean : ∀ q : ℕ, 2 ≤ q → q < d → ¬ q ∣ m) :
    (∀ q ∈ (traceFactorStrip B fuel d m).1, Nat.Prime q ∧ q ≤ B) ∧
    (traceFactorStrip B fuel d m).1.prod * (traceFactorStrip B fuel d m).2 = m ∧
    (∀ q : ℕ, 2 ≤ q → q ≤ B → ¬ q ∣ (traceFactorStrip B fuel d m).2) := by
  induction fuel generalizing d m with
  | zero =>
    rw [traceFactorStrip]
    exact ⟨by simp, by simp, fun q hq hB => hclean q hq (by omega)⟩
  | succ fuel ih =>
    rw [traceFactorStrip]
    split
    · next h =>
      split
      · next hdiv =>
        have hp : d.Prime := Nat.prime_def_lt'.mpr
          ⟨hd, fun q hq hlt hdq => hclean q hq hlt (hdq.trans hdiv)⟩
        have hpos := Nat.div_pos (Nat.le_of_dvd hm hdiv) hp.pos
        have hlog : (m / d).log2 + 1 ≤ m.log2 := by
          apply (Nat.le_log2 hm.ne').mpr
          rw [pow_succ]
          exact (Nat.mul_le_mul (Nat.log2_self_le hpos.ne') hd).trans (Nat.div_mul_le_self m d)
        obtain ⟨hs, hprod, hres⟩ := ih d (m / d) hpos hd (by omega)
          (fun q hq hlt hq' => hclean q hq hlt (hq'.trans (Nat.div_dvd_of_dvd hdiv)))
        dsimp only
        refine ⟨?_, ?_, hres⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hp, h.1⟩
          · exact hs q hq
        · rw [List.prod_cons, mul_assoc, hprod, Nat.mul_div_cancel' hdiv]
      · next hdiv =>
        apply ih (d + 1) m hm (by omega) (by omega)
        intro q hq hlt
        by_cases he : q = d
        · exact he ▸ hdiv
        exact hclean q hq (by omega)
    · next h =>
      refine ⟨by simp, by simp, ?_⟩
      intro q hq hB hdiv
      have hle := Nat.le_of_dvd hm hdiv
      exact hclean q hq (by omega) hdiv

/-- The list contains repeated factors. The second entry is the untested cofactor. -/
def traceSmallSplit (n : ℕ) : List ℕ × ℕ :=
  let L := aksBits n
  traceFactorStrip (L ^ 2) (L ^ 2 + L) 2 (n - 1)

def traceSmallFactors (n : ℕ) : List ℕ := (traceSmallSplit n).1

theorem traceSmallSplit_spec {n : ℕ} (hn : 1 < n) :
    (∀ q ∈ traceSmallFactors n, Nat.Prime q ∧ q ≤ aksBits n ^ 2) ∧
    (traceSmallFactors n).prod * (traceSmallSplit n).2 = n - 1 ∧
    (∀ q : ℕ, 2 ≤ q → q ≤ aksBits n ^ 2 → ¬ q ∣ (traceSmallSplit n).2) := by
  have hlog : (n - 1).log2 ≤ n.log2 :=
    (Nat.le_log2 (by omega : n ≠ 0)).mpr
      ((Nat.log2_self_le (by omega : n - 1 ≠ 0)).trans (Nat.sub_le _ _))
  exact traceFactorStrip_spec (aksBits n ^ 2) (aksBits n ^ 2 + aksBits n) 2 (n - 1)
    (by omega) le_rfl (by unfold aksBits; omega) (fun _ _ _ => by omega)

theorem traceSmallFactors_spec {n : ℕ} (hn : 1 < n) :
    (∀ q ∈ traceSmallFactors n, Nat.Prime q) ∧ (traceSmallFactors n).prod ∣ n - 1 ∧
      (traceSmallFactors n).length ≤ aksBits n := by
  obtain ⟨hs, hprod, _⟩ := traceSmallSplit_spec hn
  have hd : (traceSmallFactors n).prod ∣ n - 1 := ⟨_, hprod.symm⟩
  have hpow (qs : List ℕ) (hq : ∀ q ∈ qs, Nat.Prime q) : 2 ^ qs.length ≤ qs.prod := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hq q List.mem_cons_self).two_le
        (ih (fun r hr => hq r (List.mem_cons_of_mem _ hr)))
  have hprime := fun q hq => (hs q hq).1
  have hle := (hpow _ hprime).trans (Nat.le_of_dvd (by omega : 0 < n - 1) hd)
  exact ⟨hprime, hd, ((Nat.le_log2 (by omega : n ≠ 0)).mpr
    (hle.trans (Nat.sub_le _ _))).trans (Nat.le_succ _)⟩

/-- Full extraction occurs exactly when every prime factor is in range. -/
theorem traceSmallFactors_complete_iff {n : ℕ} (hn : 1 < n) :
    (traceSmallFactors n).prod = n - 1 ↔
      ∀ q : ℕ, q.Prime → q ∣ n - 1 → q ≤ aksBits n ^ 2 := by
  obtain ⟨hs, hprod, hres⟩ := traceSmallSplit_spec hn
  constructor
  · intro he q hp hq
    have hperm := Nat.primeFactorsList_unique he (fun r hr => (hs r hr).1)
    have hmem := (Nat.mem_primeFactorsList_iff_dvd (by omega : n - 1 ≠ 0) hp).mpr hq
    exact (hs q (hperm.mem_iff.mpr hmem)).2
  · intro hsmall
    have he : (traceSmallSplit n).2 = 1 := by
      by_contra hne
      obtain ⟨q, hp, hq⟩ := Nat.exists_prime_and_dvd hne
      have hd : q ∣ n - 1 := by rw [← hprod]; exact dvd_mul_of_dvd_right hq _
      exact hres q hp.two_le (hsmall q hp hd) hq
    rwa [he, mul_one] at hprod

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceSmallSplit_spec
#print axioms CompactDualSpectrum.traceSmallFactors_spec
#print axioms CompactDualSpectrum.traceSmallFactors_complete_iff
