import PrimeOrderSearch
import PrimeQuarterOrbit

namespace CompactDualSpectrum

/-- Number of coefficient products in one schoolbook cyclic multiplication per shift. -/
def orderWeight (n r : ℕ) : ℕ := pairedCheckCount (aksBits n) r * r ^ 2

private def prefers (w : ℕ → ℕ) (a b : ℕ) : Prop :=
  w a ≤ w b ∧ (w a = w b → a ≤ b)

private theorem prefers_refl (w : ℕ → ℕ) (a : ℕ) : prefers w a a :=
  ⟨le_rfl, fun _ => le_rfl⟩

private theorem prefers_trans {w : ℕ → ℕ} {a b c : ℕ}
    (hab : prefers w a b) (hbc : prefers w b c) : prefers w a c := by
  unfold prefers at *
  omega

/-- Scan in ascending order. Replace the incumbent only on a strict improvement. -/
private def improve (test : ℕ → Bool) (w : ℕ → ℕ) (best r : ℕ) : ℕ :=
  if test r ∧ w r < w best then r else best

private theorem improve_spec {test : ℕ → Bool} (w : ℕ → ℕ) {best r : ℕ}
    (hb : test best = true) (hlt : best < r) :
    let c := improve test w best r
    best ≤ c ∧ c ≤ r ∧ test c = true ∧ prefers w c best ∧ (test r = true → prefers w c r) := by
  unfold improve
  split
  · next h =>
    exact ⟨hlt.le, le_rfl, h.1, ⟨h.2.le, fun he => (h.2.ne he).elim⟩,
      fun _ => prefers_refl w r⟩
  · next h =>
    exact ⟨le_rfl, hlt.le, hb, prefers_refl w best,
      fun hr => ⟨le_of_not_gt (fun hw => h ⟨hr, hw⟩), fun _ => hlt.le⟩⟩

/-- The current modulus has already competed against the incumbent. Stop at the
strong threshold or before the next square exceeds the best known weight. -/
private def weightScan (weak strong : ℕ → Bool) (w : ℕ → ℕ) (best current : ℕ) :
    ℕ → ℕ × ℕ
  | 0 => (best, current)
  | fuel + 1 =>
    if strong current then (best, current)
    else if w best < (current + 1) ^ 2 then (best, current)
    else weightScan weak strong w (improve weak w best (current + 1)) (current + 1) fuel

private theorem weightScan_spec {weak strong : ℕ → Bool} {w : ℕ → ℕ}
    {best current hi fuel : ℕ} (hw : ∀ r, r ^ 2 ≤ w r)
    (hend : strong hi = true) (hfirst : ∀ i, current ≤ i → strong i = true → hi ≤ i)
    (hb : weak best = true) (hbc : best ≤ current) (hcap : current ^ 2 ≤ w best)
    (hu : current ≤ hi) (hf : hi ≤ current + fuel) :
    let z := weightScan weak strong w best current fuel
    best ≤ z.1 ∧ z.1 ≤ z.2 ∧ current ≤ z.2 ∧ z.2 ≤ hi ∧ z.2 ^ 2 ≤ w z.1 ∧
      weak z.1 = true ∧ prefers w z.1 best ∧
      ∀ r, current < r → r ≤ hi → weak r = true → prefers w z.1 r := by
  induction fuel generalizing best current with
  | zero =>
    exact ⟨le_rfl, hbc, le_rfl, hu, hcap, hb, prefers_refl w _, fun _ h₁ h₂ _ => by omega⟩
  | succ fuel ih =>
    rw [weightScan]
    split
    · next h =>
      have := hfirst _ le_rfl h
      exact ⟨le_rfl, hbc, le_rfl, hu, hcap, hb, prefers_refl w _, fun _ h₁ h₂ _ => by omega⟩
    · next h =>
      split
      · next hcut =>
        refine ⟨le_rfl, hbc, le_rfl, hu, hcap, hb, prefers_refl w _, ?_⟩
        intro r hr _ _
        have hlt := hcut.trans_le ((Nat.pow_le_pow_left hr 2).trans (hw r))
        exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
      · next hcut =>
        have hnext : current + 1 ≤ hi :=
          lt_of_le_of_ne hu (fun he => h (he.symm ▸ hend))
        obtain ⟨hbi, hin, hiw, hib, hir⟩ := improve_spec w hb (Nat.lt_succ_of_le hbc)
        have hnew : (current + 1) ^ 2 ≤ w (improve weak w best (current + 1)) := by
          unfold improve
          split
          · exact hw _
          · exact le_of_not_gt hcut
        obtain ⟨hiz, hze, hcz, hzu, hzw, hzt, hzi, hzr⟩ :=
          ih (fun i hci => hfirst i (by omega)) hiw hin hnew hnext (by omega)
        refine ⟨hbi.trans hiz, hze, (Nat.le_succ _).trans hcz, hzu, hzw, hzt,
          prefers_trans hzi hib, ?_⟩
        intro r hlo hhi hr
        rcases (show current + 1 ≤ r from hlo).eq_or_lt with rfl | hlt
        · exact prefers_trans hzi (hir hr)
        · exact hzr r hlt hhi hr

private def weightResult (n : ℕ) : ℕ × ℕ :=
  let D := (aksBits n - 1) ^ 2
  let U := aksBits n ^ 2
  let lo := orderScan n D
  weightScan (passesAt n D) (passesAt n U) (orderWeight n) lo lo (scanLimit n U)

/-- Least modulus minimizing the weight among valid weak-threshold moduli
up to and including the first strong-threshold modulus. -/
def minWeightOrder (n : ℕ) : ℕ := (weightResult n).1

/-- Last modulus examined by the weighted search. -/
def weightScanEnd (n : ℕ) : ℕ := (weightResult n).2

private theorem minWeightOrder_result {n : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n) :
    let D := (aksBits n - 1) ^ 2
    let hi := orderScan n (aksBits n ^ 2)
    (orderScan n D ≤ weightScanEnd n ∧ weightScanEnd n ^ 2 ≤ orderWeight n (minWeightOrder n) ∧
      weightScanEnd n ≤ hi) ∧
    1 < minWeightOrder n ∧ minWeightOrder n ≤ hi ∧ passesAt n D (minWeightOrder n) = true ∧
      ∀ r, 1 < r → passesAt n D r = true → r ≤ hi → prefers (orderWeight n) (minWeightOrder n) r := by
  let D := (aksBits n - 1) ^ 2
  let lo := orderScan n D
  let hi := orderScan n (aksBits n ^ 2)
  have hD : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hDU : D ≤ aksBits n ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  obtain ⟨hl, _, hcl, hol⟩ := orderScan_spec hn hD
  obtain ⟨hu, hlim, hcu, hou⟩ := orderScan_spec hn (hD.trans hDU)
  have hlu : lo ≤ hi := orderScan_min hn hD hu hcu fun k hk hkD => hou k hk (hkD.trans hDU)
  have hlpass : passesAt n D lo = true := (passesAt_spec hn hl D).mpr ⟨hcl, hol⟩
  have hupass : passesAt n (aksBits n ^ 2) hi = true :=
    (passesAt_spec hn hu _).mpr ⟨hcu, hou⟩
  have hfirst : ∀ i, lo ≤ i → passesAt n (aksBits n ^ 2) i = true → hi ≤ i := by
    intro i hi' ht
    have hir : 1 < i := hl.trans_le hi'
    obtain ⟨hc, ho⟩ := (passesAt_spec hn hir _).mp ht
    exact orderScan_min hn (hD.trans hDU) hir hc ho
  have hw (r : ℕ) : r ^ 2 ≤ orderWeight n r :=
    Nat.le_mul_of_pos_left _ (show 0 < pairedCheckCount (aksBits n) r from Nat.succ_pos _)
  obtain ⟨hzl, hze, hzl', hzu', hzw, hzt, hzb, hzr⟩ := weightScan_spec hw hupass hfirst hlpass
    le_rfl (hw lo) hlu (hlim.trans (Nat.le_add_left _ lo))
  refine ⟨⟨hzl', hzw, hzu'⟩, lt_of_lt_of_le hl hzl, hze.trans hzu', hzt, ?_⟩
  intro r hr ht hhi
  obtain ⟨hc, ho⟩ := (passesAt_spec hn hr D).mp ht
  have hlo : lo ≤ r := orderScan_min hn hD hr hc ho
  rcases hlo.eq_or_lt with rfl | hlt
  · exact hzb
  · exact hzr r hlt hhi ht

theorem weightScanEnd_spec {n : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n) :
    orderScan n ((aksBits n - 1) ^ 2) ≤ weightScanEnd n ∧
    weightScanEnd n ^ 2 ≤ orderWeight n (minWeightOrder n) ∧
    weightScanEnd n ≤ orderScan n (aksBits n ^ 2) :=
  (minWeightOrder_result hn hL).1

theorem minWeightOrder_spec {n : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n) :
    1 < minWeightOrder n ∧ minWeightOrder n ≤ orderScan n (aksBits n ^ 2) ∧
    n.Coprime (minWeightOrder n) ∧
    ∀ k : ℕ, 0 < k → k ≤ (aksBits n - 1) ^ 2 → ¬ minWeightOrder n ∣ n ^ k - 1 := by
  obtain ⟨_, hr, hu, ht, _⟩ := minWeightOrder_result hn hL
  exact ⟨hr, hu, (passesAt_spec hn hr _).mp ht⟩

theorem minWeightOrder_le {n r : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n)
    (hr : 1 < r) (hc : n.Coprime r)
    (ho : ∀ k : ℕ, 0 < k → k ≤ (aksBits n - 1) ^ 2 → ¬ r ∣ n ^ k - 1)
    (hu : r ≤ orderScan n (aksBits n ^ 2)) :
    orderWeight n (minWeightOrder n) ≤ orderWeight n r :=
  ((minWeightOrder_result hn hL).2.2.2.2 r hr ((passesAt_spec hn hr _).mpr ⟨hc, ho⟩) hu).1

theorem minWeightOrder_tie {n r : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n)
    (hr : 1 < r) (hc : n.Coprime r)
    (ho : ∀ k : ℕ, 0 < k → k ≤ (aksBits n - 1) ^ 2 → ¬ r ∣ n ^ k - 1)
    (hu : r ≤ orderScan n (aksBits n ^ 2))
    (he : orderWeight n (minWeightOrder n) = orderWeight n r) :
    minWeightOrder n ≤ r :=
  ((minWeightOrder_result hn hL).2.2.2.2 r hr ((passesAt_spec hn hr _).mpr ⟨hc, ho⟩) hu).2 he

end CompactDualSpectrum

#print axioms CompactDualSpectrum.weightScanEnd_spec
#print axioms CompactDualSpectrum.minWeightOrder_spec
#print axioms CompactDualSpectrum.minWeightOrder_le
#print axioms CompactDualSpectrum.minWeightOrder_tie
