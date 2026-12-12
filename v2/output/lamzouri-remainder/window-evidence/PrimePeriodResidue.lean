import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Field images of the period algebra

The construction uses only the characteristic of the algebra. Neither
the algebra nor the modulus is assumed to be a field or a prime.
-/

namespace CompactDualSpectrum

/-- Reduction at any prime dividing the characteristic. -/
theorem exists_period_residue {A : Type} [CommRing A] {n p : ℕ} [CharP A n]
    (hn : 1 < n) (hp : p.Prime) (hd : p ∣ n) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K p), Nonempty (A →+* K) := by
  obtain ⟨q, hq⟩ := hd
  have hpos : 0 < q := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hq; omega)
  have hlt : q < n := by
    rw [hq]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
  have hnu : (p : A) ∈ nonunits A := by
    intro hu
    have hz : (p : A) * q = 0 := by
      rw [← Nat.cast_mul, ← hq, CharP.cast_eq_zero A n]
    exact (Nat.not_dvd_of_pos_of_lt hpos hlt)
      ((CharP.cast_eq_zero_iff A n q).mp (hu.mul_right_eq_zero.mp hz))
  obtain ⟨I, hI, hm⟩ := exists_max_ideal_of_mem_nonunits hnu
  letI := Ideal.Quotient.field I
  have hchar : CharP (A ⧸ I) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact hm
  exact ⟨A ⧸ I, inferInstance, hchar, ⟨Ideal.Quotient.mk I⟩⟩

/-- Nonvanishing after every field specialization certifies invertibility. -/
theorem unit_of_all_field_images {A : Type} [CommRing A] {a : A}
    (h : ∀ (K : Type) [Field K] (f : A →+* K), f a ≠ 0) : IsUnit a := by
  by_contra hu
  obtain ⟨I, hI, hm⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hu)
  letI := Ideal.Quotient.field I
  exact h (A ⧸ I) (Ideal.Quotient.mk I) (Ideal.Quotient.eq_zero_iff_mem.mpr hm)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.exists_period_residue
#print axioms CompactDualSpectrum.unit_of_all_field_images
