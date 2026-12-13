import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# A cyclotomic obstruction for odd Fourier periods

Adjoin a primitive (4m)-th root to ℚ inside ℂ. The resulting field
contains i and all m-th roots of unity. If it also contained a square
root of 2, it would contain a primitive eighth root. For odd m the
corresponding least common multiple is 8m, and its cyclotomic degree
is twice the dimension of our field.
-/

noncomputable section
namespace CompactDualSpectrum.Direct
open Polynomial

private def phase (n : ℕ) : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)

private theorem phase_primitive {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (phase n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

/-- The complex field generated over ℚ by a primitive (4m)-th root of unity. -/
def cyclo (m : ℕ) : Subfield ℂ :=
  (IntermediateField.adjoin ℚ {phase (4*m)}).toSubfield

private theorem phase_mem (m : ℕ) : phase (4*m) ∈ cyclo m :=
  IntermediateField.mem_adjoin_simple_self ℚ _

private theorem period_pos {m : ℕ} (hm : Odd m) : 0 < 4*m := Nat.mul_pos (by decide) hm.pos

/-- Every (4m)-th root is a power of the chosen generator. -/
theorem cyclo_mem {m : ℕ} (hm : Odd m) {z : ℂ} (hz : z^(4*m) = 1) : z ∈ cyclo m := by
  letI : NeZero (4*m) := ⟨(period_pos hm).ne'⟩
  obtain ⟨k, _, rfl⟩ := (phase_primitive (period_pos hm)).eq_pow_of_pow_eq_one hz
  exact (cyclo m).pow_mem (phase_mem m) k

theorem cyclo_root_mem {m : ℕ} (hm : Odd m) {z : ℂ} (hz : z^m = 1) : z ∈ cyclo m := by
  apply cyclo_mem hm
  rw [Nat.mul_comm, pow_mul, hz, one_pow]

theorem cyclo_I_mem {m : ℕ} (hm : Odd m) : Complex.I ∈ cyclo m := by
  apply cyclo_mem hm
  rw [pow_mul, Complex.I_pow_four, one_pow]

theorem cyclo_gauss_mem {m : ℕ} (hm : Odd m) (a b : ℚ) :
    (a : ℂ) + (b : ℂ) * Complex.I ∈ cyclo m :=
  (cyclo m).add_mem (by simp) ((cyclo m).mul_mem (by simp) (cyclo_I_mem hm))

/-- Conjugation sends the generator to its inverse and preserves the field. -/
theorem cyclo_star_mem {m : ℕ} (hm : Odd m) {z : ℂ} (hz : z ∈ cyclo m) :
    star z ∈ cyclo m := by
  refine IntermediateField.adjoin_induction ℚ (s := {phase (4*m)})
    (p := fun x _ => star x ∈ cyclo m) ?_ ?_ ?_ ?_ ?_ hz
  · intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    have hn := Complex.norm_eq_one_of_pow_eq_one
      (phase_primitive (period_pos hm)).pow_eq_one (period_pos hm).ne'
    rw [Complex.star_def, ← Complex.inv_eq_conj hn]
    exact (cyclo m).inv_mem (phase_mem m)
  · intro q
    simp
  · intro x y _ _ hx hy
    rw [star_add]
    exact (cyclo m).add_mem hx hy
  · intro x _ hx
    rw [star_inv₀]
    exact (cyclo m).inv_mem hx
  · intro x y _ _ hx hy
    rw [star_mul]
    exact (cyclo m).mul_mem hy hx

private theorem eighth_root {z : ℂ} (he : z^2 = 2) :
    IsPrimitiveRoot ((1+Complex.I)/z) 8 := by
  let w := (1+Complex.I)/z
  have h2 : w^2 = Complex.I := by
    unfold w
    rw [div_pow, he, div_eq_iff two_ne_zero]
    linear_combination Complex.I_sq
  have h4 : w^4 = -1 := by rw [show 4 = 2*2 by decide, pow_mul, h2, Complex.I_sq]
  have h8 : w^8 = 1 := by rw [show 8 = 2*4 by decide, pow_mul, h2, Complex.I_pow_four]
  have ho : orderOf w = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) (show w^4 ≠ 1 by rw [h4]; norm_num) h8
  rw [← ho]
  exact IsPrimitiveRoot.orderOf w

/-- A primitive eighth root would require twice the available dimension. -/
theorem cyclo_no_eighth {m : ℕ} (hm : Odd m) {w : ℂ} (hw : w ∈ cyclo m) :
    ¬ IsPrimitiveRoot w 8 := by
  intro hw8
  let L := IntermediateField.adjoin ℚ {phase (4*m)}
  have hn := period_pos hm
  have hp := phase_primitive hn
  have hint : IsIntegral ℚ (phase (4*m)) := (hp.isIntegral hn).tower_top
  letI : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hint
  have hd : Module.finrank ℚ L = (4*m).totient := by
    letI : NeZero (4*m) := ⟨hn.ne'⟩
    unfold L
    rw [IntermediateField.adjoin.finrank hint,
      ← hp.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hn),
      natDegree_cyclotomic]
  have hx : IsPrimitiveRoot (⟨w, hw⟩ : L) 8 :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hw8
  have hy : IsPrimitiveRoot (⟨phase (4*m), phase_mem m⟩ : L) (4*m) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hp
  have hl := hx.lcm_totient_le_finrank hy
    (cyclotomic.irreducible_rat (Nat.lcm_pos (by decide) hn))
  have he : Nat.lcm 8 (4*m) = 2*(4*m) := by
    rw [show 8 = 4*2 by decide, Nat.lcm_mul_left, (Nat.coprime_two_left.mpr hm).lcm_eq_mul]
    omega
  have hdiv : 2 ∣ 4*m := dvd_mul_of_dvd_left (by decide) m
  rw [he, Nat.totient_mul_of_prime_of_dvd Nat.prime_two hdiv, hd] at hl
  have hpos := Nat.totient_pos.mpr hn
  omega

/-- For each odd Fourier period m, the field containing its phases and i
obtained by adjoining a primitive (4m)-th root excludes both square roots of two. -/
theorem cyclo_no_two (m : ℕ) (hm : Odd m) : ∀ z ∈ cyclo m, z^2 ≠ (2:ℂ) := by
  intro z hz he
  have hw := (cyclo m).div_mem ((cyclo m).add_mem (cyclo m).one_mem (cyclo_I_mem hm)) hz
  exact cyclo_no_eighth hm hw (eighth_root he)

#print axioms cyclo_mem
#print axioms cyclo_root_mem
#print axioms cyclo_I_mem
#print axioms cyclo_gauss_mem
#print axioms cyclo_star_mem
#print axioms cyclo_no_eighth
#print axioms cyclo_no_two

end CompactDualSpectrum.Direct
