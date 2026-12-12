import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index

/-!
At a root of unity whose order is a proper divisor of an odd modulus, the
coprimality polynomial cannot take the prime value `-1`. Reduction of the
unit group repeats every term of the smaller sum equally often. The common
multiplicity would have to divide one in the algebraic integers.
-/

open Finset

namespace CompactDualSpectrum

private theorem multiplicity_eq_one {k : ℕ} {t : ℂ} (ht : IsIntegral ℤ t)
    (h : (k : ℂ) * t = -1) : k = 1 := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp at h
  have he : (k : ℂ)⁻¹ = -t := inv_eq_of_mul_eq_one_right (by rw [mul_neg, h, neg_neg])
  have hr : IsIntegral ℤ (k : ℚ)⁻¹ := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp
    rw [map_inv₀, map_natCast, he]
    exact ht.neg
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
  have hm' : (k : ℚ) * (m : ℚ) = 1 := by
    change (m : ℚ) = (k : ℚ)⁻¹ at hm
    rw [hm, mul_inv_cancel₀ (by exact_mod_cast hk)]
  have hm'' : (k : ℤ) * m = 1 := by exact_mod_cast hm'
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp ⟨m, by simpa using hm''.symm⟩)

private theorem sum_over_units {n : ℕ} [NeZero n] (z : ℂ) :
    (∑ k ∈ (range n).filter (fun k ↦ k.Coprime n), z ^ k) =
      ∑ u : (ZMod n)ˣ, z ^ (u : ZMod n).val := by
  symm
  refine sum_bij (fun u _ ↦ (u : ZMod n).val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · exact fun u _ ↦ mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · exact fun _ _ _ _ h ↦ Units.ext (ZMod.val_injective n h)
  · intro k hk
    obtain ⟨hlt, hcop⟩ := mem_filter.mp hk
    refine ⟨ZMod.unitOfCoprime k hcop, mem_univ _, ?_⟩
    simp only [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt (mem_range.mp hlt)]

/-- At a root of order dividing `d`, reduction modulo `d` gives a common
integer multiplicity in the sum and in the Euler totient. -/
theorem coprime_sum_reduction {n d : ℕ} [NeZero n] [NeZero d] (hd : d ∣ n)
    {z : ℂ} (hz : z ^ d = 1) :
    ∃ k : ℕ, n.totient = d.totient * k ∧
      (∑ a ∈ (range n).filter (fun a ↦ a.Coprime n), z ^ a) =
        (k : ℂ) * ∑ b ∈ (range d).filter (fun b ↦ b.Coprime d), z ^ b := by
  let π := ZMod.unitsMap hd
  let k := #{u : (ZMod n)ˣ | π u = 1}
  have hπ : Function.Surjective π := ZMod.unitsMap_surjective hd
  have hf (v : (ZMod d)ˣ) : #{u : (ZMod n)ˣ | π u = v} = k :=
    MonoidHom.card_fiber_eq_of_mem_range π (hπ v) (hπ 1)
  refine ⟨k, ?_, ?_⟩
  · have hc := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := π)
      (fun _ _ ↦ mem_univ _)
    simp only [hf, sum_const, smul_eq_mul, card_univ, ZMod.card_units_eq_totient] at hc
    exact hc
  · rw [sum_over_units, sum_over_units, ← sum_fiberwise univ π, mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    calc
      _ = ∑ _u ∈ univ.filter (fun u ↦ π u = v), z ^ (v : ZMod d).val := by
        refine sum_congr rfl fun u hu ↦ ?_
        rw [← (mem_filter.mp hu).2, ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast]
        exact pow_eq_pow_mod _ hz
      _ = _ := by rw [sum_const, hf, nsmul_eq_mul]

/-- At every proper divisor of an odd modulus, the repeated sum of roots
of unity cannot be `-1`. -/
theorem coprime_sum_ne_neg_one_of_proper_divisor {n d : ℕ} (hn : Odd n)
    (hd : d ∣ n) (hlt : d < n) {z : ℂ} (hz : z ^ d = 1) :
    (∑ k ∈ (range n).filter (fun k ↦ k.Coprime n), z ^ k) ≠ -1 := by
  haveI : NeZero n := ⟨hn.pos.ne'⟩
  have hdpos := Nat.pos_of_dvd_of_pos hd hn.pos
  haveI : NeZero d := ⟨hdpos.ne'⟩
  obtain ⟨k, hc, hs⟩ := coprime_sum_reduction hd hz
  intro h
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hdpos (by rw [hz]; exact isIntegral_one)
  have hk : k = 1 := multiplicity_eq_one (IsIntegral.sum _ (fun _ _ ↦ hi.pow _)) (hs.symm.trans h)
  rw [hk, mul_one] at hc
  have he := (Nat.eq_or_eq_of_totient_eq_totient hd hc.symm).resolve_left hlt.ne
  exact hn.not_two_dvd_nat ⟨d, he.symm⟩

/-- A mode of order dividing `n / p` detects a nontrivial shared factor. -/
theorem coprime_sum_ne_neg_one_of_prime_dvd {n p : ℕ} (hn : Odd n)
    (hp : p.Prime) (hpn : p ∣ n) {z : ℂ} (hz : z ^ (n / p) = 1) :
    (∑ k ∈ (range n).filter (fun k ↦ k.Coprime n), z ^ k) ≠ -1 :=
  coprime_sum_ne_neg_one_of_proper_divisor hn (Nat.div_dvd_of_dvd hpn)
    (Nat.div_lt_self hn.pos hp.one_lt) hz

end CompactDualSpectrum

#print axioms CompactDualSpectrum.coprime_sum_reduction
#print axioms CompactDualSpectrum.coprime_sum_ne_neg_one_of_proper_divisor
#print axioms CompactDualSpectrum.coprime_sum_ne_neg_one_of_prime_dvd
