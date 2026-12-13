import PrimeTraceBranch
import PrimeTraceEscape
import PrimeModeDecision

/-!
# Simultaneous misses of the fixed two-seed tests

Choose primes for which both seed offsets are squares in the prime
field. The lifted modes return at (p - 1)/2. Projection to any even
factor of p - 1 preserves an early return at half that factor. On the
other side, every projected order must still divide p - 1, so an order
dividing p + 1 can be at most two.
-/

namespace CompactDualSpectrum

open GridComparison

private theorem trace_project_half {p x r : ℕ} (hp : p.Prime)
    (hx : traceFast (x : ZMod p) ((p - 1) / 2) = 2)
    (hr : r ∣ p - 1) (h2 : 2 ∣ r) :
    traceFast (traceFast (x : ZMod p) ((p - 1) / r)) (r / 2) = 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let φ := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have he : (p - 1) / r * (r / 2) = (p - 1) / 2 := by
    rw [← Nat.mul_div_cancel ((p - 1) / r * (r / 2)) Nat.two_pos, mul_assoc,
      Nat.div_mul_cancel h2, Nat.div_mul_cancel hr]
  apply φ.injective
  rw [traceFast_map, traceFast_map, traceFast_comp, he, ← traceFast_map, hx]

/-- Failure at every predecessor projection whose list includes 2.
The other list entries need no primality assumption for this obstruction. -/
theorem traceIndicesCheck_minus_miss {p : ℕ} (hp : p.Prime)
    (hb : traceFast (bR.toNat : ZMod p) ((p - 1) / 2) = 2)
    (hx : traceFast (xR : ZMod p) ((p - 1) / 2) = 2)
    (qs : List ℕ) (hr : qs.prod ∣ p - 1) (h2 : 2 ∈ qs) :
    traceIndicesCheck p (p - 1) qs = false := by
  haveI : Fact p.Prime := ⟨hp⟩
  let xy := traceProjection p (p - 1) qs.prod
  have heven : 2 ∣ qs.prod := List.dvd_prod h2
  have ha : traceFast (xy.1 : ZMod p) (qs.prod / 2) = 2 := by
    simp only [xy, traceProjection, ZMod.natCast_zmod_val]
    exact trace_project_half hp hb hr heven
  have hc : traceFast (xy.2 : ZMod p) (qs.prod / 2) = 2 := by
    simp only [xy, traceProjection, ZMod.natCast_zmod_val]
    exact trace_project_half hp hx hr heven
  have block (a : ℕ) (hh : traceFast (a : ZMod p) (qs.prod / 2) = 2)
      (ht : traceOrderCheck p a qs.prod qs = true) : False := by
    have hu := ((traceOrderCheck_iff ..).mp ht).2.2 2 h2
    rw [hh, sub_self] at hu
    exact not_isUnit_zero hu
  apply Bool.eq_false_iff.mpr
  intro ht
  simp only [traceIndicesCheck, Bool.and_eq_true, Bool.or_eq_true] at ht
  rcases ht.2 with (h | h) | h
  · exact block xy.1 ha h
  · exact block xy.2 hc h
  · change traceJointCheck p xy.1 xy.2 qs.prod qs = true at h
    simp only [traceJointCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    have hu := h.2.2.2.2.2.1
    rw [ha, sub_self, ZMod.val_zero, Nat.coprime_zero_left] at hu
    exact hp.ne_one hu

private theorem trace_project_plus_block {p x : ℕ} {qs : List ℕ} (hp : p.Prime)
    (h4 : p % 4 = 1)
    (hx : traceFast (x : ZMod p) ((p - 1) / 2) = 2)
    (hr : qs.prod ∣ p + 1) (hbig : p.sqrt + 1 < qs.prod)
    (hq : ∀ q ∈ qs, Nat.Prime q) (k : ℕ)
    (ht : traceOrderCheck p (traceFast (x : ZMod p) k).val qs.prod qs = true) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let φ := algebraMap (ZMod p) K
  obtain ⟨z, hz, he⟩ := gaussianPair_exists (φ (x : ZMod p))
  have hzpow : z ^ ((p - 1) / 2) = 1 := by
    rw [← trace_pair_two_iff hz, he, ← traceFast_map, hx, map_ofNat]
  have hpair : gaussianPair (z ^ k) = ((traceFast (x : ZMod p) k).val : K) := by
    rw [← traceFast_pair hz, he, ← traceFast_map, ← map_natCast φ, ZMod.natCast_zmod_val]
  have hord := traceOrderCheck_exact (by omega : 0 < qs.prod) hq ht
    (dvd_refl p) (pow_ne_zero _ hz) hpair
  have hd : qs.prod ∣ (p - 1) / 2 := by
    rw [← hord, orderOf_dvd_iff_pow_eq_one, pow_right_comm, hzpow, one_pow]
  have hle : 1 ≤ p.sqrt := Nat.le_sqrt.mpr (by simpa using hp.one_le)
  have hm : qs.prod ∣ p - 1 := hd.trans (Nat.div_dvd_of_dvd (by omega))
  have hd2 := Nat.dvd_sub hr hm
  rw [show p + 1 - (p - 1) = 2 by have := hp.one_lt; omega] at hd2
  have := Nat.le_of_dvd Nat.two_pos hd2
  omega

/-- No prime-factor list on the successor side can certify a sufficiently
large order, even if the successor is completely factored. -/
theorem traceIndicesCheck_plus_miss {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1)
    (hb : traceFast (bR.toNat : ZMod p) ((p - 1) / 2) = 2)
    (hx : traceFast (xR : ZMod p) ((p - 1) / 2) = 2)
    (qs : List ℕ) (hr : qs.prod ∣ p + 1) (hq : ∀ q ∈ qs, Nat.Prime q) :
    traceIndicesCheck p (p + 1) qs = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  simp only [traceIndicesCheck, traceProjection, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at ht
  rcases ht with ⟨hbig, (h | h) | h⟩
  · exact trace_project_plus_block hp h4 hb hr hbig hq _ h
  · exact trace_project_plus_block hp h4 hx hr hbig hq _ h
  · simp only [traceJointCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    have hd := h.2.1.trans hr
    omega

private theorem trace_miss_square {p B : ℕ} [Fact p.Prime] (hp : Odd p)
    (hr : p ≡ 1 [MOD 4 * (B + 2).factorial]) (a : ℤ) (ha : a.natAbs ≤ B + 2) :
    IsSquare (a : ZMod p) := by
  by_cases h : a = 0
  · rw [h, Int.cast_zero]
    exact IsSquare.zero
  have hd : 4 * a.natAbs ∣ 4 * (B + 2).factorial :=
    Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (Int.natAbs_pos.mpr h) ha)
  apply ZMod.isSquare_of_jacobiSym_eq_one
  rw [jacobiSym.mod_right a hp]
  exact (congrArg (jacobiSym a) (hr.of_dvd hd)).trans
    ((jacobiSym.mod_right a (by decide : Odd 1)).symm.trans (jacobiSym.one_right a))

private theorem trace_miss_cubic {p M t : ℕ} (hp : p.Prime) (h36 : p % 36 = 1)
    (hm : 0 < M) (hl : M ≤ p.sqrt) (ht : p - 1 = M * (3 * t + 1)) (x : ℕ) :
    cubicScreen p x = none := by
  apply cubicScreen_none hp
  intro a k hs ha
  have hres (j : ℕ) : cubicMode p (a % p) j = cubicMode p a j := by
    induction j with
    | zero => rw [cubicMode, cubicMode, ZMod.natCast_mod]
    | succ j ih => rw [cubicMode, cubicMode, ih]
  have hseed : ∃ i < p, cubicMode p i k = -1 :=
    ⟨_, Nat.mod_lt a hp.pos, (hres k).trans ha⟩
  rcases (cubic_seed_iff hp (by omega)).mp hseed with h | h
  · rw [ht] at h
    have hc : Nat.Coprime 3 (3 * t + 1) :=
      Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    have := Nat.le_of_dvd hm ((hc.pow_left (k + 1)).dvd_of_dvd_mul_right h)
    omega
  · have h3 := (dvd_pow_self 3 (Nat.succ_ne_zero k)).trans h
    omega

/-- The progression 1 + M modulo 3M keeps the square offsets while
bounding the entire three-part of p - 1 by M. -/
theorem trace_half_prime_family (B bound : ℕ) :
    ∃ p : ℕ, bound < p ∧ p.Prime ∧ p % 36 = 1 ∧
      (∀ x ≤ B, traceFast (x : ZMod p) ((p - 1) / 2) = 2) ∧
      (∀ x, cubicScreen p x = none) ∧ modeAttempt p = none := by
  let M := 36 * (4 * (B + 2).factorial)
  have hm : 0 < M := by unfold M; positivity
  have h36M : 36 ∣ M := dvd_mul_right 36 _
  have h3M : 3 ∣ M := (by decide : 3 ∣ 36).trans h36M
  have hc : (M + 1).Coprime (3 * M) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm,
      Nat.coprime_self_add_left.mpr (Nat.coprime_one_left M)⟩
  obtain ⟨p, hb, hp, hr⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max bound (M * M + M)) (by omega : 3 * M ≠ 0) hc
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (by omega : M + 1 ≤ p)).mp hr.symm
  have he : p - 1 = M * (3 * t + 1) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm M 3]
    omega
  have hbase : p ≡ 1 [MOD M] := ((Nat.modEq_iff_dvd' hp.one_le).mpr ⟨_, he⟩).symm
  have h36 : p % 36 = 1 := hbase.of_dvd h36M
  have hj : p ≡ 1 [MOD 4 * (B + 2).factorial] := hbase.of_dvd (dvd_mul_left _ 36)
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have hp2 : ¬ p ∣ 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr hp2
  have hco := trace_miss_cubic hp h36 hm (Nat.le_sqrt.mpr (by omega)) he
  refine ⟨p, by omega, hp, h36, ?_, hco, ?_⟩
  · intro x hx
    have hu : IsSquare ((x : ZMod p) + 2) := by
      simpa only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using
        trace_miss_square ho hj ((x : ℤ) + 2) (by omega)
    have hv : IsSquare ((x : ZMod p) - 2) := by
      simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using
        trace_miss_square ho hj ((x : ℤ) - 2) (by omega)
    obtain ⟨w, hw, hwx⟩ := trace_square_lift h2 hu hv
    rw [← hwx, trace_pair_two_iff (pow_ne_zero 2 hw), ← pow_mul,
      show 2 * ((p - 1) / 2) = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hw]
  · simp [modeAttempt, hco, show p % 12 ≠ 5 by omega]

private theorem trace_two_mem {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) :
    2 ∈ traceSmallFactors p := by
  obtain ⟨hs, he, hr⟩ := traceSmallSplit_spec hp.one_lt
  have hl : 2 ≤ aksBits p := Nat.succ_le_succ ((Nat.le_log2 hp.ne_zero).mpr hp.two_le)
  have hno := hr 2 le_rfl (hl.trans (Nat.le_self_pow (by decide) _))
  have hd : 2 ∣ (traceSmallFactors p).prod * (traceSmallSplit p).2 := by rw [he]; omega
  have hd' := (Nat.prime_two.dvd_mul.mp hd).resolve_right hno
  have hz : (traceSmallFactors p).prod ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at he
    have := hp.one_lt
    omega
  have hperm := Nat.primeFactorsList_unique rfl (fun q hq => (hs q hq).1)
  exact hperm.mem_iff.mpr ((Nat.mem_primeFactorsList_iff_dvd hz Nat.prime_two).mpr hd')

/-- Arbitrarily large primes defeat the two fixed seeds on both sides
at once, including a retry with all prime factors of p - 1 or p + 1. -/
theorem trace_miss_unbounded (bound : ℕ) :
    ∃ p : ℕ, bound < p ∧ p.Prime ∧ p % 36 = 1 ∧ traceQuick p = false ∧
      (∀ qs : List ℕ, qs.prod ∣ p - 1 → 2 ∈ qs → traceIndicesCheck p (p - 1) qs = false) ∧
      (∀ qs : List ℕ, qs.prod ∣ p + 1 → (∀ q ∈ qs, Nat.Prime q) →
        traceIndicesCheck p (p + 1) qs = false) ∧
      (∀ x, cubicScreen p x = none) ∧ modeAttempt p = none := by
  obtain ⟨p, hb, hp, h36, hhalf, hc, ha⟩ := trace_half_prime_family (max bR.toNat xR) bound
  have h4 : p % 4 = 1 := by omega
  have hm := traceIndicesCheck_minus_miss hp
    (hhalf _ (le_max_left _ _)) (hhalf _ (le_max_right _ _))
  have hplus := traceIndicesCheck_plus_miss hp h4
    (hhalf _ (le_max_left _ _)) (hhalf _ (le_max_right _ _))
  refine ⟨p, hb, hp, h36, ?_, hm, hplus, hc, ha⟩
  have hm' := hm _ (traceSmallFactors_spec hp.one_lt).2.1 (trace_two_mem hp h4)
  obtain ⟨hqs, hd, _⟩ := traceSmallFactors_spec (n := p + 2) (by omega)
  rw [show p + 2 - 1 = p + 1 by omega] at hd
  simp [traceQuick, hm', hplus _ hd hqs]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceIndicesCheck_minus_miss
#print axioms CompactDualSpectrum.traceIndicesCheck_plus_miss
#print axioms CompactDualSpectrum.trace_half_prime_family
#print axioms CompactDualSpectrum.trace_miss_unbounded
