import PrimeTraceRadix

/-!
# Stripping prime factors from a return index

For each supplied prime q, divide the current index by q if the smaller
index still returns. Repeated factors appear separately. For a prime
modulus a complete list for n - 1 recovers the exact unit order. For a
general modulus the output remains a candidate to be checked.
-/

namespace CompactDualSpectrum

def traceStrip (n x : ℕ) : ℕ → List ℕ → ℕ
  | e, [] => e
  | e, q :: qs =>
    if q ∣ e ∧ traceFast (x : ZMod n) (e / q) = 2 then
      traceStrip n x (e / q) qs
    else traceStrip n x e qs

def traceOrderCandidate (n a : ℕ) (qs : List ℕ) :=
  traceStrip n (traceSplitSeed n a) (n - 1) qs

theorem traceStrip_dvd (n x e : ℕ) (qs : List ℕ) : traceStrip n x e qs ∣ e := by
  induction qs generalizing e with
  | nil => exact dvd_refl e
  | cons q qs ih =>
    rw [traceStrip]
    split
    · next h => exact (ih _).trans (Nat.div_dvd_of_dvd h.1)
    · exact ih _

theorem traceOrderCandidate_dvd (n a : ℕ) (qs : List ℕ) :
    traceOrderCandidate n a qs ∣ n - 1 :=
  traceStrip_dvd _ _ _ _

theorem traceSplit_return {n a : ℕ} [Fact n.Prime] (ha : 0 < a) (han : a < n) (r : ℕ) :
    traceFast (traceSplitSeed n a : ZMod n) r = 2 ↔ (a : ZMod n) ^ r = 1 := by
  have hp : n.Prime := Fact.out
  have hc : a.Coprime n := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha han)).symm
  obtain ⟨hz, he⟩ := traceSplitSeed_lift hc (dvd_refl n)
  rw [← he, trace_pair_two_iff hz]

/-- At each step the current index is t times a cofactor u, and u divides
the product of the unprocessed entries. A failed test excludes q from u. -/
private theorem traceStrip_order {n x t u : ℕ} {qs : List ℕ} (ht : 0 < t)
    (hret : ∀ r : ℕ, traceFast (x : ZMod n) r = 2 ↔ t ∣ r)
    (hu : u ∣ qs.prod) (hq : ∀ q ∈ qs, Nat.Prime q) :
    traceStrip n x (t * u) qs = t := by
  induction qs generalizing u with
  | nil =>
    rw [List.prod_nil, Nat.dvd_one] at hu
    rw [traceStrip, hu, mul_one]
  | cons q qs ih =>
    have hp := hq q List.mem_cons_self
    have hr := fun r h => hq r (List.mem_cons_of_mem _ h)
    rw [List.prod_cons] at hu
    by_cases hdiv : q ∣ u
    · obtain ⟨v, rfl⟩ := hdiv
      have he : t * (q * v) / q = t * v := by
        rw [mul_left_comm, Nat.mul_div_cancel_left _ hp.pos]
      have htest : traceFast (x : ZMod n) (t * (q * v) / q) = 2 := by
        rw [hret, he]
        exact dvd_mul_right _ _
      rw [traceStrip, if_pos ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _, htest⟩, he]
      exact ih ((Nat.mul_dvd_mul_iff_left hp.pos).mp hu) hr
    · have hc := (hp.coprime_iff_not_dvd.mpr hdiv).symm
      rw [traceStrip, if_neg]
      · exact ih (hc.dvd_of_dvd_mul_left hu) hr
      · intro h
        obtain ⟨v, hv⟩ := (hret _).mp h.2
        have he : t * u = t * (q * v) := by
          calc
            _ = q * (t * u / q) := (Nat.mul_div_cancel' h.1).symm
            _ = _ := by rw [hv, mul_left_comm]
        exact hdiv ⟨v, Nat.eq_of_mul_eq_mul_left ht he⟩

/-- The list need not be sorted. Every multiplicity is accounted for. -/
theorem traceOrderCandidate_eq {n a : ℕ} [Fact n.Prime] {qs : List ℕ}
    (ha : 0 < a) (han : a < n) (hprod : qs.prod = n - 1)
    (hq : ∀ q ∈ qs, Nat.Prime q) :
    traceOrderCandidate n a qs = orderOf (a : ZMod n) := by
  have hp : n.Prime := Fact.out
  have h0 : (a : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ha han
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  have ht := Nat.pos_of_dvd_of_pos hd (Nat.sub_pos_of_lt hp.one_lt)
  obtain ⟨u, hu⟩ := hd
  rw [traceOrderCandidate, hu]
  apply traceStrip_order ht _ _ hq
  · intro r
    rw [traceSplit_return ha han, orderOf_dvd_iff_pow_eq_one]
  · rw [hprod, hu]
    exact dvd_mul_left _ _

theorem traceOrderCandidate_examples :
    traceOrderCandidate 31 2 [5, 2, 3] = 5 ∧ traceOrderCandidate 17 4 [2, 2, 2, 2] = 4 := by
  decide +kernel

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceStrip_dvd
#print axioms CompactDualSpectrum.traceOrderCandidate_dvd
#print axioms CompactDualSpectrum.traceSplit_return
#print axioms CompactDualSpectrum.traceOrderCandidate_eq
#print axioms CompactDualSpectrum.traceOrderCandidate_examples
