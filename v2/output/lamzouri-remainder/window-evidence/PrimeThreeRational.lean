import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Linear actions of period dividing eight in dimension at most three

If `T⁸ v = v`, the difference `T⁴ v - v` is killed by `X⁴ + 1`. When
this eighth cyclotomic polynomial is irreducible over the coefficient
field, it is coprime to the characteristic polynomial by degree.
Bézout and Cayley–Hamilton then force the difference to vanish.
The irreducibility condition holds over the rationals.
-/

namespace CompactDualSpectrum.Three

open Polynomial

private theorem eighth_polynomial {K : Type*} [Field K] : cyclotomic 8 K = X ^ 4 + 1 := by
  rw [show 8 = (2 : ℕ) ^ (2 + 1) by rfl, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add, add_comm,
    show (2 : ℕ)^2 = 4 from rfl]

theorem field_eight {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hirr : Irreducible (cyclotomic 8 K)) (hd : Module.finrank K V ≤ 3)
    (T : Module.End K V) (v : V) (h8 : (T^8) v = v) :
    (T^4) v = v := by
  let e := algEquivMatrix (Module.finBasis K V)
  have hch : aeval T (e T).charpoly = 0 := by
    apply e.injective
    rw [← aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  have hc : IsCoprime (cyclotomic 8 K) (e T).charpoly := by
    apply hirr.coprime_iff_not_dvd.mpr
    intro hdiv
    have hdeg := natDegree_le_of_dvd hdiv (e T).charpoly_monic.ne_zero
    rw [natDegree_cyclotomic, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdeg
    exact (by decide : ¬ Nat.totient 8 ≤ 3) (hdeg.trans hd)
  let w := (T^4) v - v
  have hw : aeval T (cyclotomic 8 K) w = 0 := by
    unfold w
    rw [eighth_polynomial, map_add, map_pow, aeval_X, map_one, LinearMap.add_apply,
      Module.End.one_apply, map_sub, ← Module.End.mul_apply, ← pow_add, h8,
      sub_add_sub_cancel, sub_self]
  obtain ⟨p, q, hpq⟩ := hc
  apply sub_eq_zero.mp
  have h := congrArg (fun r : K[X] => aeval T r w) hpq.symm
  simpa only [map_add, map_mul, map_one, Module.End.one_apply, LinearMap.add_apply,
    Module.End.mul_apply, hw, hch, LinearMap.zero_apply, map_zero, add_zero] using h

theorem rational_eight {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hd : Module.finrank ℚ V ≤ 3) (T : Module.End ℚ V) (v : V) (h8 : (T^8) v = v) :
    (T^4) v = v :=
  field_eight (cyclotomic.irreducible_rat (by decide)) hd T v h8

#print axioms field_eight
#print axioms rational_eight

end CompactDualSpectrum.Three
