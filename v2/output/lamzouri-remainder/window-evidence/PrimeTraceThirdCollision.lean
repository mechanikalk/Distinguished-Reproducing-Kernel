import PrimeTraceEcho
import PrimeTraceThirdEcho

/-!
# A composite collision at both the half and third indices

Observe all four Jacobi symbols. For either seed and any finite list of
harmonics, ask whether the resulting trace returns to 2 at either query
index. A composite reproduces the complete pair of response tables of
the P-256 field prime. Other indices and additional arithmetic information
fall outside this observation model.
-/

namespace CompactDualSpectrum

open GridComparison

abbrev TraceThirdObservations := TraceObservations × (Bool → List ℕ → Bool)

/-- A true selector chooses the generator abscissa, a false one chooses b. -/
def traceThirdObservations (n : ℕ) : TraceThirdObservations :=
  (traceObservations n, fun chooseX ks =>
    let a := if chooseX then xR else bR.toNat
    decide (traceFast (ks.foldl traceFast (a : ZMod n)) ((n - 1) / 3) = 2))

/-- The initial responses that determine these tables. -/
structure TraceThirdPattern (n : ℕ) : Prop where
  bSigns : jacobiSym (bR - 2) n = -1 ∧ jacobiSym (bR + 2) n = -1
  xSigns : jacobiSym ((xR : ℤ) - 2) n = -1 ∧ jacobiSym ((xR : ℤ) + 2) n = -1
  bHalf : traceFast (bR.toNat : ZMod n) ((n - 1) / 2) = -2
  xHalf : traceFast (xR : ZMod n) ((n - 1) / 2) = -2
  bThird : traceFast (bR.toNat : ZMod n) ((n - 1) / 3) = -1
  xThird : traceFast (xR : ZMod n) ((n - 1) / 3) = 2

theorem traceThirdPattern_p256 : TraceThirdPattern pR :=
  ⟨p256_critical_symbols, p256_generator_symbols, p256_trace_negative_halves_checked.2,
    p256_trace_negative_halves_checked.1, p256_third_contrast.2, p256_third_contrast.1⟩

abbrev traceThirdComposite : ℕ := 202270894617907

theorem traceThirdComposite_factor :
    traceThirdComposite = 7111099 * 28444393 ∧ traceThirdComposite % 6 = 1 ∧
      ¬ traceThirdComposite.Prime := by
  have hc : ¬ Nat.Prime (7111099 * 28444393) := Nat.not_prime_mul (by decide) (by decide)
  exact ⟨rfl, rfl, hc⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem traceThirdPattern_composite : TraceThirdPattern traceThirdComposite := by
  constructor
  · norm_num [bR, traceThirdComposite]
  · norm_num [xR, traceThirdComposite]
  all_goals decide +kernel

/-- The half table tests parity. The third table always returns true on
the abscissa, and tests divisibility by three on the coefficient. -/
theorem traceThirdObservations_formula {n : ℕ} (hn : 4 < n) (h : TraceThirdPattern n) :
    traceThirdObservations n =
      (((-1, -1, -1, -1), fun _ ks => decide (Even ks.prod)),
        fun chooseX ks => chooseX || decide (3 ∣ ks.prod)) := by
  haveI : NeZero n := ⟨by omega⟩
  have hm2 : (-2 : ZMod n) ≠ 2 := by
    intro he
    have hd : n ∣ 4 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_ofNat]
      linear_combination -he
    exact hn.not_ge (Nat.le_of_dvd (by decide) hd)
  have hm1 : (-1 : ZMod n) ≠ 2 := by
    intro he
    have hd : n ∣ 3 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_ofNat]
      linear_combination -he
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [traceThirdObservations, traceObservations, h.bSigns.1, h.bSigns.2,
      h.xSigns.1, h.xSigns.2]
  · funext chooseX ks
    have hh : traceFast ((if chooseX then xR else bR.toNat : ℕ) : ZMod n)
        ((n - 1) / 2) = -2 := by
      split
      · exact h.xHalf
      · exact h.bHalf
    dsimp only [traceThirdObservations, traceObservations]
    rw [traceHalf_response hh]
    rcases Nat.even_or_odd ks.prod with hk | hk
    · simp [hk, hk.neg_one_pow]
    · simp [Nat.not_even_iff_odd.mpr hk, hk.neg_one_pow, hm2]
  · funext chooseX ks
    dsimp only [traceThirdObservations]
    rw [traceFast_foldl_response]
    cases chooseX
    · by_cases hd : 3 ∣ ks.prod <;> simp [h.bThird, traceFast_neg_one, hd, hm1]
    · simp [h.xThird, traceFast_two]

theorem traceThirdObservations_equal :
    traceThirdObservations pR = traceThirdObservations traceThirdComposite := by
  rw [traceThirdObservations_formula (by decide +kernel) traceThirdPattern_p256,
    traceThirdObservations_formula (by decide +kernel) traceThirdPattern_composite]

/-- Even simultaneous access to both complete tables and the four
Jacobi signs cannot decide primality. -/
theorem traceThirdObservations_insufficient :
    ¬ ∃ f : TraceThirdObservations → Bool,
      ∀ n : ℕ, 4 < n → (f (traceThirdObservations n) = true ↔ n.Prime) := by
  rintro ⟨f, h⟩
  have hp := (h pR (by decide +kernel)).mpr p256_field_prime
  rw [traceThirdObservations_equal] at hp
  exact traceThirdComposite_factor.2.2 ((h traceThirdComposite (by decide +kernel)).mp hp)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceThirdPattern_p256
#print axioms CompactDualSpectrum.traceThirdComposite_factor
#print axioms CompactDualSpectrum.traceThirdPattern_composite
#print axioms CompactDualSpectrum.traceThirdObservations_formula
#print axioms CompactDualSpectrum.traceThirdObservations_equal
#print axioms CompactDualSpectrum.traceThirdObservations_insufficient
