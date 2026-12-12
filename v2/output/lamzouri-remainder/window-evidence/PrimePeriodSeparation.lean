import PrimePairedStage
import Mathlib.Algebra.Ring.Aut

/-!
# Separation after reduction of a pseudofield

A period-d automorphism on the generator induces the n-th power map
on its images in any field. A unit difference at each prime quotient
of d prevents a shorter period after applying the ring homomorphism.
-/

namespace CompactDualSpectrum

theorem lp_pow_mod {A : Type} [CommRing A] {d : ℕ} (σ : A ≃+* A) (α : A)
    (hcycle : (σ ^ d) α = α) (i : ℕ) : (σ ^ (i % d)) α = (σ ^ i) α := by
  rw [RingAut.coe_pow] at hcycle
  rw [RingAut.coe_pow, RingAut.coe_pow]
  exact (show Function.IsPeriodicPt σ d α from hcycle).iterate_mod_apply i

theorem lp_power_iterate {A K : Type} [CommRing A] [Field K] {n : ℕ}
    (σ : A ≃+* A) (α : A) (hn : σ α = α ^ n) (f : A →+* K) (i : ℕ) :
    f ((σ ^ i) α) = (fun x : K => x ^ n)^[i] (f α) := by
  induction i with
  | zero => rw [pow_zero, RingAut.one_apply, Function.iterate_zero_apply]
  | succ i ih =>
    rw [pow_succ, RingAut.mul_apply, hn, map_pow, map_pow, ih,
      Function.iterate_succ_apply']

theorem lp_separation {A K : Type} [CommRing A] [Field K] {n d : ℕ}
    (hd : 0 < d) (σ : A ≃+* A) (α : A) (hn : σ α = α ^ n)
    (hcycle : (σ ^ d) α = α)
    (hunit : ∀ l : ℕ, l.Prime → l ∣ d → IsUnit ((σ ^ (d / l)) α - α))
    (f : A →+* K) : Function.Injective (fun i : Fin d => f ((σ ^ i.val) α)) := by
  let g := fun x : K => x ^ n
  let t := Function.minimalPeriod g (f α)
  have hmap (i : ℕ) : f ((σ ^ i) α) = g^[i] (f α) := lp_power_iterate σ α hn f i
  have ht : t ∣ d := by
    apply Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
    change g^[d] (f α) = f α
    rw [← hmap, hcycle]
  have heq : t = d := by
    obtain ⟨a, ha⟩ := ht
    suffices a = 1 by simpa only [this, mul_one] using ha.symm
    by_contra hne
    have hdiv : a.minFac ∣ d := ha.symm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd a) t
    have hshort : t ∣ d / a.minFac := by
      have hpos : 0 < t := Nat.pos_of_dvd_of_pos ⟨a, ha⟩ hd
      rw [Nat.dvd_div_iff_mul_dvd hdiv, ha, Nat.mul_comm a.minFac,
        Nat.mul_dvd_mul_iff_left hpos]
      exact Nat.minFac_dvd a
    have hret : Function.IsPeriodicPt g (d / a.minFac) (f α) :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hshort
    have hnezero := ((hunit a.minFac (Nat.minFac_prime hne) hdiv).map f).ne_zero
    rw [map_sub, hmap, hret.eq, sub_self] at hnezero
    exact hnezero rfl
  intro i j hij
  change f ((σ ^ i.val) α) = f ((σ ^ j.val) α) at hij
  rw [hmap, hmap] at hij
  apply Fin.ext
  exact Function.iterate_injOn_Iio_minimalPeriod (f := g) (x := f α)
    (show i.val < t from i.isLt.trans_eq heq.symm)
    (show j.val < t from j.isLt.trans_eq heq.symm) hij

end CompactDualSpectrum

#print axioms CompactDualSpectrum.lp_pow_mod
#print axioms CompactDualSpectrum.lp_power_iterate
#print axioms CompactDualSpectrum.lp_separation
