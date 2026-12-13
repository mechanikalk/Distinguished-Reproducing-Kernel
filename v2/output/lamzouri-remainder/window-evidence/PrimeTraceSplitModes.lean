import PrimeTraceThirdEcho
import PrimeTraceRadix

/-!
# Splitting a residual by successive trace harmonics

At step j the composition has index 2 · 3 · … · j. Test the three
residues in order, stopping as soon as a proper gcd is found. A miss
carries no primality information. The schedule charges all three ladders
at every step, even if an earlier gcd stops the search.
-/

namespace CompactDualSpectrum

open GridComparison

/-- The parent determines the schedule, independently of the residual. -/
def traceModeIndices (n : ℕ) : List ℕ := List.range' 2 (aksBits n - 1)

private def traceModeSearch (m : ℕ) :
    List ℕ → ZMod m → ZMod m → ZMod m → Option (ℕ × ℕ)
  | [], _, _, _ => none
  | j :: js, b, x, a =>
    let b' := traceFast b j
    let x' := traceFast x j
    let a' := traceFast a j
    let g := m.gcd (b' - 2).val
    let h := m.gcd (x' - 2).val
    let k := m.gcd (a' - 2).val
    if 1 < g ∧ g < m then some (g, m / g)
    else if 1 < h ∧ h < m then some (h, m / h)
    else if 1 < k ∧ k < m then some (k, m / k)
    else traceModeSearch m js b' x' a'

/-- Run the three traces modulo m. The third starts at the reciprocal
pair for base 2. Soundness of a split uses only the gcd checks. -/
def traceModeSplit (n m : ℕ) : Option (ℕ × ℕ) :=
  if m ≤ 1 then none else
    traceModeSearch m (traceModeIndices n) bR.toNat xR (traceSplitSeed m 2)

private theorem traceModeFactor_spec {m z u v : ℕ}
    (hg : 1 < m.gcd z ∧ m.gcd z < m)
    (h : some (m.gcd z, m / m.gcd z) = some (u, v)) :
    1 < u ∧ 1 < v ∧ u * v = m := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left m z)
  refine ⟨hg.1, ?_, he⟩
  by_contra! hle
  have hmul := Nat.mul_le_mul_left (m.gcd z) hle
  rw [he, mul_one] at hmul
  exact hg.2.not_ge hmul

private theorem traceModeSearch_spec {m u v : ℕ} {js : List ℕ} {b x a : ZMod m}
    (h : traceModeSearch m js b x a = some (u, v)) : 1 < u ∧ 1 < v ∧ u * v = m := by
  induction js generalizing b x a with
  | nil => contradiction
  | cons j js ih =>
    rw [traceModeSearch] at h
    split at h
    · exact traceModeFactor_spec (by assumption) h
    split at h
    · exact traceModeFactor_spec (by assumption) h
    split at h
    · exact traceModeFactor_spec (by assumption) h
    · exact ih h

theorem traceModeSplit_spec {n m u v : ℕ} (h : traceModeSplit n m = some (u, v)) :
    1 < u ∧ 1 < v ∧ u * v = m := by
  unfold traceModeSplit at h
  split at h
  · contradiction
  · exact traceModeSearch_spec h

/-- Three ladder calls and at most three gcds per scheduled index. -/
theorem traceModeCalls_le (n : ℕ) :
    3 * (traceModeIndices n).length ≤ 3 * aksBits n := by
  rw [traceModeIndices, List.length_range']
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem traceModeIndices_bounds {n j : ℕ} (hn : 5 ≤ n) (hj : j ∈ traceModeIndices n) :
    2 ≤ j ∧ j ≤ aksBits n ∧ j ≤ n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hj
  have hlt : n.log2 < n := Nat.lt_two_pow_self.trans_le (Nat.log2_self_le (by omega : n ≠ 0))
  rw [one_mul]
  unfold aksBits at *
  omega

/-- A zero seed counts the products at every seed, by traceFastProducts_eq.
Only ladder products receive the schoolbook weight here. -/
def traceModeBudget (n : ℕ) : ℕ :=
  3 * ((traceModeIndices n).map (traceFastProducts (0 : ZMod n))).sum * aksBits n ^ 2

theorem traceModeBudget_le {n : ℕ} (hn : 5 ≤ n) :
    traceModeBudget n ≤ 6 * aksBits n ^ 4 := by
  let costs := (traceModeIndices n).map (traceFastProducts (0 : ZMod n))
  have hc (a : ℕ) (ha : a ∈ costs) : a ≤ 2 * aksBits n := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    have h := (traceModeIndices_bounds hn hj).2.2
    have hlog := (Nat.le_log2 (by omega : n ≠ 0)).mpr
      ((Nat.log2_self_le (by have := (traceModeIndices_bounds hn hj).1; omega : j ≠ 0)).trans h)
    exact (traceFastProducts_le _ _).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hlog))
  have hs := List.sum_le_card_nsmul costs _ hc
  simp only [costs, List.length_map, smul_eq_mul] at hs
  unfold traceModeBudget
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hs)).trans ?_
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (traceModeCalls_le n))).trans ?_
  exact le_of_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem traceModeSplit_examples :
    traceModeSplit 233687 116843 = some (331, 353) ∧
    traceModeSplit 2149105433 268638179 = some (2017, 133187) ∧
    traceModeSplit 636407 318203 = none ∧
    traceModeSplit 254699 127349 = none ∧
    traceModeSplit 318203 159101 = some (389, 409) := by
  decide +kernel

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceModeSplit_spec
#print axioms CompactDualSpectrum.traceModeCalls_le
#print axioms CompactDualSpectrum.traceModeIndices_bounds
#print axioms CompactDualSpectrum.traceModeBudget_le
#print axioms CompactDualSpectrum.traceModeSplit_examples
