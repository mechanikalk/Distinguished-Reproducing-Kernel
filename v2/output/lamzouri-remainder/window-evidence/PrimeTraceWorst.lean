import PrimeTraceDecision
import PrimeTraceCubicAvoid
import PrimeTraceProgressionGuard

/-!
# Worst-case cost of this harmonic decision, including its guards

The two prime factors can be made arbitrarily large. They have the same
signs on the fixed offsets and never hit a critical point of the cubic
screen. No valid order certificate can accept a composite. The resulting
full search therefore visits every residue. The conclusion concerns this
algorithm and this seed search only.
-/

namespace CompactDualSpectrum

/-- Number of order tests at the top of the exhaustive part. This
ignores all other work and is zero when a bounded branch decides. -/
def traceFinalChecks (n : ℕ) : ℕ :=
  match traceCombined n with
  | some _ => 0
  | none => traceFirstChecks n

private theorem unit_at_factors {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (a : ZMod (p*q))
    (ha : ZMod.castHom (dvd_mul_right p q) (ZMod p) a ≠ 0)
    (hb : ZMod.castHom (dvd_mul_left q p) (ZMod q) a ≠ 0) : IsUnit a := by
  have hc {r : ℕ} (hr : r.Prime) (hd : r ∣ p*q) (hh : ZMod.castHom hd (ZMod r) a ≠ 0) :
      a.val.Coprime r := by
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    apply hh
    rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]
    exact h
  have h := (ZMod.isUnit_iff_coprime a.val (p*q)).mpr
    (Nat.coprime_mul_iff_right.mpr ⟨hc hp _ ha, hc hq _ hb⟩)
  rwa [ZMod.natCast_zmod_val] at h

theorem traceCombined_misses_semiprimes (bound : ℕ) :
    ∃ p q : ℕ, bound < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      ¬ (p*q).Prime ∧ traceCombined (p*q) = none ∧ traceFinalChecks (p*q) = p*q+2 := by
  obtain ⟨p, q, hb, hlt, hp, hq, h5, hp20, hp3, hq20, hq3, hg⟩ :=
    trace_guard_family bound
  haveI : NeZero (p*q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hn : 5 < p*q := h5.trans_le (Nat.le_mul_of_pos_right _ hq.pos)
  have hc : ¬ (p*q).Prime := Nat.not_prime_mul hp.one_lt.ne' hq.one_lt.ne'
  have ha : traceAuto (p*q) = false := Bool.eq_false_iff.mpr (fun h => hc (traceAuto_prime h))
  have ho : p*q % 2 = 1 := by rw [Nat.mul_mod, show p%2=1 by omega, show q%2=1 by omega]
  have hmod : p*q % 3 = 1 := by rw [Nat.mul_mod, hp3, hq3]
  have ha' : traceAttempt (p*q) = none := by
    simp [traceAttempt, show ¬ p*q < 5 by omega, ho, hg, ha]
  have hs : cubicScreen (p*q) 3 = none := by
    apply cubicScreen_none_of_units (by omega)
    intro k
    obtain ⟨hpa, hpb⟩ := trace_cubic_avoid hp h5 hp20 hp3 (dvd_mul_right p q) k
    obtain ⟨hqa, hqb⟩ := trace_cubic_avoid hq (by omega) hq20 hq3 (dvd_mul_left q p) k
    constructor
    · apply unit_at_factors hp hq
      · rw [map_sub, map_pow, map_one]; exact sub_ne_zero.mpr hpa
      · rw [map_sub, map_pow, map_one]; exact sub_ne_zero.mpr hqa
    · apply unit_at_factors hp hq
      · rw [map_sub, map_pow, map_ofNat]; exact sub_ne_zero.mpr hpb
      · rw [map_sub, map_pow, map_ofNat]; exact sub_ne_zero.mpr hqb
  have h12 : ¬ p*q % 12 = 5 := by omega
  have hf : traceCombined (p*q) = none := by
    simp [traceCombined, ha', modeAttempt, hs, h12]
  refine ⟨p, q, hb, hlt, hp, hq, hc, hf, ?_⟩
  rw [traceFinalChecks, hf]
  exact (traceFirst_composite hn.le hc).2

private theorem log_six_small (C n : ℕ) (hn : 2^(8 * (C * 8^6 + 1)) ≤ n) :
    C * aksBits n ^ 6 ≤ n := by
  let k := n.log2 / 8
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by positivity) hn).ne'
  have h := (Nat.le_log2 hn0).mpr hn
  have hk : C * 8^6 + 1 ≤ k := by unfold k; omega
  have hb : aksBits n ≤ 8 * 2^k := by
    have hhi : n.log2 < 8 * (k + 1) := by unfold k; omega
    have := Nat.lt_two_pow_self (n := k)
    unfold aksBits
    omega
  calc
    _ ≤ C * (8 * 2^k)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 6)
    _ = C * 8^6 * (2^k)^6 := by rw [mul_pow, mul_assoc]
    _ ≤ (2^k)^2 * (2^k)^6 := by
      have hle : C * 8^6 ≤ 2^k := (Nat.le_of_succ_le hk).trans (Nat.lt_two_pow_self (n := k)).le
      exact Nat.mul_le_mul_right _ (hle.trans (Nat.le_self_pow (by decide) _))
    _ = 2^(8*k) := by rw [← pow_add, ← pow_mul, mul_comm k]
    _ ≤ n := (Nat.pow_le_pow_right (by decide) (by unfold k; omega : 8*k ≤ n.log2)).trans
      (Nat.log2_self_le hn0)

/-- No uniform sixth-power upper bound even on this subset of the
order tests of the complete guarded algorithm. -/
theorem trace_guarded_above_six (C bound : ℕ) :
    ∃ p q : ℕ, bound < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ ¬ (p*q).Prime ∧
      traceCombined (p*q) = none ∧ C * aksBits (p*q)^6 < traceFinalChecks (p*q) := by
  obtain ⟨p, q, hb, hlt, hp, hq, hc, hf, he⟩ :=
    traceCombined_misses_semiprimes (max bound (2^(8 * (C * 8^6 + 1))))
  refine ⟨p, q, (le_max_left _ _).trans_lt hb, hlt, hp, hq, hc, hf, ?_⟩
  rw [he]
  have hn := (le_max_right _ _).trans (hb.le.trans (Nat.le_mul_of_pos_right p hq.pos))
  exact (log_six_small C _ hn).trans_lt (by omega)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceCombined_misses_semiprimes
#print axioms CompactDualSpectrum.trace_guarded_above_six
