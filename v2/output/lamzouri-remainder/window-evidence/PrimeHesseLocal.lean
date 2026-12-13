import PrimeK3CM
import Mathlib.NumberTheory.Padics.Hensel

/-!
# Local cubic symmetry at 3

The positive discriminant D = 4p − t² satisfies D/3 ≡ 1 mod 3.
Hensel supplies a unit square root in the 3-adic integers. The resulting
identity holds in any commutative 3-adic algebra containing Frobenius.
Applying it to the 3-adic Tate module requires the Frobenius relation.
It is separate from an algebraic endomorphism in the rational CM field.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.Hesse

open Polynomial

def localDisc : ℤ := absDisc / 3

theorem local_disc_eq : 3 * localDisc = absDisc := by decide +kernel
theorem local_disc_mod : (3:ℤ) ∣ 1 - localDisc := by decide +kernel

private theorem two_norm : ‖(2 : ℤ_[3])‖ = 1 := by
  simpa using (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by decide)

/-- Select the square root congruent to one modulo three. -/
theorem local_disc_root :
    ∃ s : ℤ_[3], s^2 = (localDisc : ℤ_[3]) ∧ IsUnit s ∧ (3 : ℤ_[3]) ∣ s-1 := by
  let f : Polynomial ℤ := X*X - C localDisc
  have hev (x : ℤ_[3]) : f.aeval x = x^2 - (localDisc : ℤ_[3]) := by
    simp [f, sq]
  have hder (x : ℤ_[3]) : f.derivative.aeval x = 2*x := by
    simp [f, derivative_mul, two_mul]
  have h1 : ‖f.derivative.aeval (1 : ℤ_[3])‖ = 1 := by
    rw [hder, mul_one, two_norm]
  have h : ‖f.aeval (1 : ℤ_[3])‖ < ‖f.derivative.aeval (1 : ℤ_[3])‖^2 := by
    rw [hev, h1, one_pow, one_pow]
    simpa only [Int.cast_sub, Int.cast_one] using
      (PadicInt.norm_int_lt_one_iff_dvd (p := 3) (1 - localDisc)).mpr local_disc_mod
  obtain ⟨s,hs,hclose,hn,_⟩ := hensels_lemma h
  rw [hev, sub_eq_zero] at hs
  rw [h1, hder, norm_mul, two_norm, one_mul] at hn
  rw [h1, PadicInt.norm_lt_one_iff_dvd] at hclose
  exact ⟨s,hs,PadicInt.isUnit_iff.mpr hn,by simpa only [Nat.cast_ofNat] using hclose⟩

variable {A : Type*} [CommRing A] [Algebra ℤ_[3] A]

private theorem two_unit : IsUnit (2 : A) := by
  simpa only [map_ofNat] using (PadicInt.isUnit_iff.mpr two_norm).map (algebraMap ℤ_[3] A)

/-- The congruence at level 3 and the exact 3-adic cubic equation
are compatible for the same choice of sign. -/
theorem local_cubic (π : A) (hπ : π^2 - (t : A)*π + (pR : A) = 0) :
    ∃ u : A, u^2 + u + 1 = 0 ∧ u^3 = 1 ∧ (3 : A) ∣ u-(π-1) := by
  obtain ⟨s,hs,hu,hc⟩ := local_disc_root
  let S := algebraMap ℤ_[3] A s
  have hS : IsUnit S := hu.map _
  have hD : 3*S^2 = 4*(pR : A) - (t : A)^2 := by
    unfold S
    rw [← map_pow, hs, map_intCast]
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_natCast, Int.cast_pow,
      absDisc] using congrArg (fun x : ℤ => (x : A)) local_disc_eq
  obtain ⟨k,hk⟩ := (two_unit.mul hS).exists_right_inv
  let u : A := k*(2*π - t - S)
  have he : S*(2*u+1) = 2*π - t := by
    unfold u
    linear_combination (2*π - t - S) * hk
  have hpoly : u^2 + u + 1 = 0 := by
    have hz : (2*S*k)^2*(u^2 + u + 1) = 0 := by
      linear_combination k^2 * ((S*(2*u+1) + (2*π - t)) * he + hD + 4 * hπ)
    simpa only [hk, one_pow, one_mul] using hz
  refine ⟨u,hpoly,by linear_combination (u-1) * hpoly,?_⟩
  have hcs : (3:A) ∣ S-1 := by
    simpa only [map_ofNat, map_sub, map_one, S] using map_dvd (algebraMap ℤ_[3] A) hc
  have hct : (3:A) ∣ (t:A) - 1 := by
    simpa only [Int.coe_castRingHom, Int.cast_ofNat, Int.cast_sub, Int.cast_one] using
      map_dvd (Int.castRingHom A) (by decide +kernel : (3:ℤ) ∣ t-1)
  obtain ⟨a,ha⟩ := hcs
  obtain ⟨b,hb⟩ := hct
  obtain ⟨j,hj⟩ := (two_unit (A := A)).exists_right_inv
  refine ⟨-j*(a*(2*u+1)+b), ?_⟩
  linear_combination j * (he - (2*u+1)*ha - hb) - (u-(π-1))*hj

theorem local_order_three [CharZero A] (π : A)
    (hπ : π^2 - (t : A)*π + (pR : A) = 0) :
    ∃ u : A, orderOf u = 3 ∧ (3 : A) ∣ u-(π-1) := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u,hu,h₃,hmod⟩ := local_cubic π hπ
  refine ⟨u,orderOf_eq_prime h₃ ?_,hmod⟩
  intro h
  rw [h] at hu
  norm_num at hu

theorem local_order_unit : IsUnit (nR : ℤ_[3]) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide +kernel))

/-- A module over the local coefficient ring cannot contain a
nonzero point killed by the published group order. -/
theorem rational_action_zero {M : Type*} [AddCommGroup M] [Module ℤ_[3] M]
    (x : M) (hx : nR • x = 0) : x = 0 := by
  obtain ⟨a,ha⟩ := local_order_unit.exists_left_inv
  calc
    x = (a * (nR:ℤ_[3])) • x := by rw [ha, one_smul]
    _ = 0 := by rw [mul_smul, Nat.cast_smul_eq_nsmul, hx, smul_zero]

theorem no_local_reduction (f : ℤ_[3] →+* ZMod nR) : False := by
  letI : Fact (1 < nR) := ⟨by decide +kernel⟩
  have hu := local_order_unit.map f
  rw [map_natCast, ZMod.natCast_self] at hu
  exact not_isUnit_zero hu

end CompactDualSpectrum.GridComparison.P256.Hesse
end

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.local_disc_eq
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.local_disc_mod
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.local_disc_root
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.local_cubic
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.local_order_three
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.local_order_unit
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.rational_action_zero
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.no_local_reduction
