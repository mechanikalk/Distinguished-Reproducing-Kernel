import PrimeEndomorphismP256

/-!
# A lower bound for a CM multiplier with a finite cubic eigenvalue

If the norm is m² and the restriction is m times a cubic eigenvalue, the
integer subring cannot supply a solution for 0 < m < n. Consequently even
a scaled relation must reach the noninteger norm threshold.
-/

namespace CompactDualSpectrum.GridComparison.P256

/-- A small norm would force v = 0 and u = ±m. The prescribed restriction
would then force the cubic eigenvalue to be a sign. -/
theorem invariant_cm_minimum (hn : nR.Prime) (r u v : ℤ) (m : ℕ) (hm : 0 < m)
    (hr : (r : ZMod nR)^2 + (r : ZMod nR) + 1 = 0)
    (he : ((u+v : ℤ) : ZMod nR) = (r : ZMod nR) * (m : ZMod nR))
    (hN : frobeniusNorm u v = (m : ℤ)^2) :
    (absDisc + 1) / 4 ≤ (m : ℤ)^2 := by
  have hplus : (1 : ZMod nR)^2 + 1 + 1 ≠ 0 := by decide +kernel
  have hminus : (-1 : ZMod nR)^2 + -1 + 1 ≠ 0 := by decide +kernel
  letI : Fact nR.Prime := ⟨hn⟩
  by_contra! h
  have hs : (m : ℤ)^2 < (nR : ℤ) :=
    h.trans (by decide +kernel : (absDisc + 1) / 4 < (nR : ℤ))
  have hs' : m^2 < nR := by exact_mod_cast hs
  have hm' : m < nR := by nlinarith
  have hm0 : (m : ZMod nR) ≠ 0 :=
    fun hh => hm'.not_ge (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m nR).mp hh))
  obtain ⟨hv, hu⟩ := norm_below_minimum u v (hN.trans_lt h)
  have he' : (r : ZMod nR) * (m : ZMod nR) = (u : ZMod nR) := by
    simpa only [hv, add_zero] using he.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.symm.trans hN) with e | e
  · have hr1 : (r : ZMod nR) = 1 := by
      apply mul_right_cancel₀ hm0
      rw [he', e, Int.cast_natCast, one_mul]
    rw [hr1] at hr
    exact hplus hr
  · have hr1 : (r : ZMod nR) = -1 := by
      apply mul_right_cancel₀ hm0
      rw [he', e, Int.cast_neg, Int.cast_natCast, neg_one_mul]
    rw [hr1] at hr
    exact hminus hr

theorem invariant_cm_floor (hn : nR.Prime) (r u v : ℤ) (m : ℕ) (hm : 0 < m)
    (hr : (r : ZMod nR)^2 + (r : ZMod nR) + 1 = 0)
    (he : ((u+v : ℤ) : ZMod nR) = (r : ZMod nR) * (m : ZMod nR))
    (hN : frobeniusNorm u v = (m : ℤ)^2) : nR ≤ 2*m^2 := by
  have hf := invariant_cm_minimum hn r u v m hm hr he hN
  have hsize : (nR : ℤ) ≤ 2*((absDisc + 1) / 4) := by decide +kernel
  have h : (nR : ℤ) ≤ 2*(m : ℤ)^2 := by omega
  exact_mod_cast h

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.invariant_cm_minimum
#print axioms CompactDualSpectrum.GridComparison.P256.invariant_cm_floor
