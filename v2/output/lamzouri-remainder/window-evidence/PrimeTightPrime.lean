import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.Int.GCD

/-!
# A lower bound on the dimension of a projective prime cycle

For an irreducible prime cyclotomic polynomial, Cayley–Hamilton forces
a linear q-cycle in dimension below q−1 to be fixed. Restriction to the
eigenspace of A^q puts a projective return in scalar form. Its dimension
d is then coprime to q in the range of interest, so the determinant
relation det(A)^q = c^d removes the scalar without extending the field.
-/

namespace CompactDualSpectrum.Tight

open Polynomial

/-- Below dimension q−1 a vector returning after q iterations is fixed. -/
theorem prime_cycle_fixed {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {q : ℕ} (hq : Nat.Prime q) (hirr : Irreducible (cyclotomic q K))
    (hd : Module.finrank K V < q-1) (T : Module.End K V) (v : V)
    (hret : (T^q) v = v) : T v = v := by
  letI : Fact q.Prime := ⟨hq⟩
  let e := algEquivMatrix (Module.finBasis K V)
  have hch : aeval T (e T).charpoly = 0 := by
    apply e.injective
    rw [← aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  have hcop : IsCoprime (cyclotomic q K) (e T).charpoly := by
    apply hirr.coprime_iff_not_dvd.mpr
    intro hdiv
    have hdeg := natDegree_le_of_dvd hdiv (e T).charpoly_monic.ne_zero
    rw [natDegree_cyclotomic, Nat.totient_prime hq,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdeg
    exact hd.not_ge hdeg
  let w := T v - v
  have hw : aeval T (cyclotomic q K) w = 0 := by
    have he := congrArg (fun p : K[X] => aeval T p v) (cyclotomic_prime_mul_X_sub_one K q)
    simpa only [w, map_mul, map_sub, aeval_X, map_one, map_pow, Module.End.mul_apply,
      LinearMap.sub_apply, Module.End.one_apply, hret, sub_self] using he
  obtain ⟨f, g, hfg⟩ := hcop
  apply sub_eq_zero.mp
  have h := congrArg (fun p : K[X] => aeval T p w) hfg.symm
  simpa only [map_add, map_mul, map_one, Module.End.one_apply, LinearMap.add_apply,
    Module.End.mul_apply, hw, hch, LinearMap.zero_apply, map_zero, add_zero] using h

/-- With d coprime to q, the determinant has the requisite power to
normalize a scalar q-th power. -/
private theorem scalar_factor {K : Type*} [Field K] {q : ℕ} (hq : Nat.Prime q) (d : ℕ) (hd : Nat.Coprime d q)
    (D c : K) (hc : c ≠ 0) (hdet : D^q = c^d) : ∃ b : K, b ≠ 0 ∧ b^q * c = 1 := by
  obtain ⟨j, _, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime hd hq.one_lt
  let k := d*j / q
  have he : k*q + 1 = d*j := by
    have h := Nat.mod_add_div (d*j) q
    rw [hj, Nat.add_comm, Nat.mul_comm q] at h
    exact h
  let b := c^k / D^j
  have hb : b^q * c = 1 := by
    unfold b
    rw [div_pow, div_mul_eq_mul_div, ← pow_mul, ← pow_succ, he, ← pow_mul,
      Nat.mul_comm j q, pow_mul D, hdet, ← pow_mul, div_self (pow_ne_zero _ hc)]
  refine ⟨b, ?_, hb⟩
  intro hz
  rw [hz, zero_pow hq.ne_zero, zero_mul] at hb
  exact zero_ne_one hb

/-- A non-fixed line returning after a prime number of iterations requires
at least q−1 coordinates if the q-th cyclotomic polynomial is irreducible.
No invertibility off the returning eigenspace is needed. -/
theorem prime_projective_min {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {q : ℕ}
    (hq : Nat.Prime q) (hirr : Irreducible (cyclotomic q K))
    (A : Module.End K V) (x : V) (c : K) (hc : c ≠ 0)
    (hret : (A^q) x = c • x) (hmove : ∀ a : K, A x ≠ a • x) :
    q-1 ≤ Module.finrank K V := by
  by_contra! hsmall
  let W := (A^q).eigenspace c
  let y : W := ⟨x, Module.End.mem_eigenspace_iff.mpr hret⟩
  have hx : x ≠ 0 := by
    intro hz
    apply hmove 0
    rw [hz, map_zero, smul_zero]
  letI : Nontrivial W := ⟨⟨y, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
  have hd := lt_of_le_of_lt W.finrank_le hsmall
  have hcop : Nat.Coprime (Module.finrank K W) q := by
    apply (hq.coprime_iff_not_dvd.mpr _).symm
    intro hdiv
    have hle := Nat.le_of_dvd (Module.finrank_pos : 0 < Module.finrank K W) hdiv
    omega
  have stable : ∀ z ∈ W, A z ∈ W := by
    intro z hz
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply,
      Module.End.mem_eigenspace_iff.mp hz, map_smul]
  let B := A.restrict stable
  have hB : B^q = c • (1 : Module.End K W) := by
    unfold B
    apply LinearMap.ext
    intro z
    rw [Module.End.pow_restrict q stable]
    exact Subtype.ext (Module.End.mem_eigenspace_iff.mp z.property)
  have hdet : (LinearMap.det B)^q = c ^ Module.finrank K W := by
    rw [← map_pow, hB, LinearMap.det_smul, map_one, mul_one]
  obtain ⟨b, hb, hbc⟩ := scalar_factor hq _ hcop _ c hc hdet
  have hclose : ((b • B)^q) y = y := by
    rw [smul_pow, hB, smul_smul, hbc, one_smul, Module.End.one_apply]
  have hfixed := prime_cycle_fixed hq hirr hd (b • B) y hclose
  have hm : b • A x = x := congrArg Subtype.val hfixed
  exact hmove b⁻¹ ((inv_smul_eq_iff₀ hb).mpr hm.symm).symm

#print axioms prime_cycle_fixed
#print axioms prime_projective_min

end CompactDualSpectrum.Tight
