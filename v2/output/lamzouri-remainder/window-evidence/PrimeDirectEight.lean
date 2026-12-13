import PrimePlanePeriod
import PrimeTransportPeriods
import PrimeTransportCard

/-!
# An order-eight orbit of iterated doubling

Taking a stride of one eighth of the verified period leaves an exact
eight-cycle through the base point. The identity is fixed, and injectivity
of doubling follows from the absence of nonzero two-torsion.
-/

namespace CompactDualSpectrum.Direct

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

def jump : ℕ := ((nR - 1) / 2) / 8

noncomputable def F : P256.E.Point → P256.E.Point :=
  (fun Q : P256.E.Point => (2 : ℕ) • Q)^[jump]

theorem F_zero : F 0 = 0 :=
  Function.iterate_fixed (f := fun Q : P256.E.Point => (2 : ℕ) • Q) (nsmul_zero (M := P256.E.Point) 2) jump

/-- The full set of return times is exactly the set of multiples of eight. -/
theorem F_return_iff (k : ℕ) : F^[k] basePoint = basePoint ↔ 8 ∣ k := by
  have hperiod : (nR - 1)/2 = jump * 8 := by decide +kernel
  have hjump : 0 < jump := by decide +kernel
  unfold F
  rw [← Function.iterate_mul, scalar_return_iff basePoint base_order,
    Nat.cast_ofNat, ← orderOf_dvd_iff_pow_eq_one, Plane.double_period,
    hperiod, Nat.mul_dvd_mul_iff_left hjump]

theorem eight_return : F^[8] basePoint = basePoint :=
  (F_return_iff 8).mpr dvd_rfl

theorem four_not_return : F^[4] basePoint ≠ basePoint :=
  mt (F_return_iff 4).mp (by decide)

theorem F_bijective : Function.Bijective F := by
  letI := finite_curve
  have hi : Function.Injective (fun Q : P256.E.Point => (2 : ℕ) • Q) := by
    intro P Q he
    apply sub_eq_zero.mp
    apply no_two_torsion
    rw [nsmul_sub]
    exact sub_eq_zero.mpr he
  exact ⟨hi.iterate jump, Finite.surjective_of_injective (hi.iterate jump)⟩

#print axioms F_zero
#print axioms F_return_iff
#print axioms eight_return
#print axioms four_not_return
#print axioms F_bijective

end CompactDualSpectrum.Direct
