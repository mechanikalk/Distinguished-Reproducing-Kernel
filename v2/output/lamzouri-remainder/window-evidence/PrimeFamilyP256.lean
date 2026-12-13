import PrimeFamilyRatio
import PrimeHesseLocal
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# One P-256 Frobenius choice for the entire tower

Hensel gives a single root in the 3-adic integers. Both coefficients
are chosen once, before any reduction or any orbit is specified.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.Hesse.Family

def trunc (m : ℕ) : ℤ_[3] →+* Layer m := PadicInt.toZModPow (m+3)

def Parameters (x y : ℤ_[3]) : Prop :=
  ∀ m, 2*trunc m x = (t : Layer m) ∧
    qNorm (trunc m x) (trunc m y) = (pR : Layer m) ∧
    mod27 m (trunc m x) = 26 ∧ mod27 m (trunc m y) = 19

private theorem half (z : ℤ_[3]) : ∃ x : ℤ_[3], 2*x = z := by
  have hu : IsUnit (2 : ℤ_[3]) := PadicInt.isUnit_iff.mpr (by
    simpa using (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by decide))
  obtain ⟨u,h⟩ := hu.exists_right_inv
  exact ⟨u*z,by rw [← mul_assoc, h, one_mul]⟩

theorem p256_parameters : ∃ x y : ℤ_[3], Parameters x y := by
  obtain ⟨s,hs,_,hc⟩ := local_disc_root
  obtain ⟨x,hx⟩ := half (t : ℤ_[3])
  obtain ⟨y,hy⟩ := half (-s)
  have hd : (3:ℤ_[3])*(localDisc:ℤ_[3]) = 4*(pR:ℤ_[3]) - (t:ℤ_[3])^2 := by
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_natCast,
      Int.cast_pow,absDisc] using congrArg (fun u : ℤ => (u:ℤ_[3])) local_disc_eq
  have hq : qNorm x y = (pR:ℤ_[3]) := by
    unfold qNorm
    apply mul_left_cancel₀ (by norm_num : (4:ℤ_[3]) ≠ 0)
    linear_combination (2*x+t)*hx + 3*(2*y-s)*hy + 3*hs + hd
  refine ⟨x,y,?_⟩
  intro m
  have hx' := congrArg (trunc m) hx
  rw [map_mul,map_ofNat,map_intCast] at hx'
  refine ⟨hx',?_,?_,?_⟩
  · simpa only [qNorm,map_add,map_pow,map_mul,map_ofNat,map_natCast] using congrArg (trunc m) hq
  · have h := congrArg (mod27 m) hx'
    rw [map_mul,map_ofNat,map_intCast,parameters27.1] at h
    exact (by decide +kernel : ∀ a : ZMod 27, 2*a = 25 → a = 26) _ h
  · let f := (mod27 m).comp (trunc m)
    have hy' := congrArg f hy
    rw [map_mul,map_ofNat,map_neg] at hy'
    have hs' := congrArg f hs
    rw [map_pow,map_intCast] at hs'
    have ht : (localDisc : ZMod 27) = 13 := parameters27.2.2.1
    rw [ht] at hs'
    obtain ⟨u,hu⟩ := hc
    have hu' := congrArg f hu
    rw [map_sub,map_one,map_mul,map_ofNat] at hu'
    have h3 : (f s).val % 3 = 1 :=
      (by decide +kernel : ∀ a b : ZMod 27, a-1 = 3*b → a.val % 3 = 1) _ _ hu'
    rw [(parameters27.2.2.2.1 _).mp ⟨h3,hs'⟩] at hy'
    exact (by decide +kernel : ∀ a : ZMod 27, 2*a = -16 → a = 19) (f y) hy'

def multiplier (x y : ℤ_[3]) (m : ℕ) :=
  localRatio (trunc m x) (trunc m y)

theorem ratio_at_level {x y : ℤ_[3]} (h : Parameters x y) (m : ℕ) :
    Phase (multiplier x y m) ∧ orderOf (multiplier x y m) = 3^(m+1) ∧
    (mod27 m).mapMatrix (multiplier x y m) = mult27 := by
  obtain ⟨ht,hp,hx,hy⟩ := h m
  exact localRatio_spec _ _ ht hp hx hy

/-- Fix the Hensel choice before quantifying over the angular points.
The two families of phases need only keep their residues modulo 27.
Coherent reduction of each family is sufficient for this assumption. -/
theorem p256_angular_orbits :
    ∃ x y : ℤ_[3], Parameters x y ∧
    ∀ (A B : ∀ m, Mat (Layer m)), (∀ m, Phase (A m)) → (∀ m, Phase (B m)) →
    ∀ (i i' : Fin 18) (j j' : Fin 3),
      (∀ m, (mod27 m).mapMatrix (A m) = mark i j) →
      (∀ m, (mod27 m).mapMatrix (B m) = mark i' j') →
      ((∀ m, ∃ n : ℕ, multiplier x y m ^ n * A m = B m) ↔ i = i') := by
  obtain ⟨x,y,h⟩ := p256_parameters
  refine ⟨x,y,h,?_⟩
  intro A B ha hb i i' j j' hA hB
  exact all_precisions (multiplier x y) A B (fun m => (ratio_at_level h m).1)
    (fun m => (ratio_at_level h m).2.1) (fun m => (ratio_at_level h m).2.2)
    ha hb i i' j j' hA hB

end CompactDualSpectrum.GridComparison.P256.Hesse.Family

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.p256_parameters
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.ratio_at_level
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.p256_angular_orbits

