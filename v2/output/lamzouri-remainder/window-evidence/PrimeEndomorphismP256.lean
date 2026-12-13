import PrimeMinusThreeTangent
import PrimeTraceThirdEcho

/-!
# Starting with an x-coordinate formula on P-256

The first part uses Mathlib's point group, including infinity. A proposed
polynomial x-coordinate must have a point above every output on the affine
curve. We disprove that requirement for two families of harmonic proposals.

The last part proves an arithmetic bound for the norm form of ℤ[π].
Identifying the geometric endomorphism ring with this order and identifying
the norm with degree are separate results from the theory of ordinary curves.
-/

namespace CompactDualSpectrum.GridComparison.P256

open WeierstrassCurve.Affine

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

abbrev F := ZMod pR
abbrev E := minusThreeCurve (bR : F)

/-- The formula must work for every point, with no affine value at infinity. -/
def IsEndomorphismX (f : F → F) : Prop :=
  ∃ φ : E.Point →+ E.Point, ∀ P, minusThreeX (φ P) = (minusThreeX P).map f

private theorem missing_fibre {f : F → F} {x y : F}
    (h : E.Nonsingular x y) (hn : ¬ IsSquare (cubicTrace (f x) + (bR : F))) :
    ¬ IsEndomorphismX f := by
  rintro ⟨φ, hφ⟩
  have hi : minusThreeX (φ (.some x y h)) = some (f x) := hφ _
  generalize φ (.some x y h) = Q at hi
  cases Q with
  | zero => simp [minusThreeX] at hi
  | some u v hv =>
    have hu : u = f x := Option.some.inj hi
    have he := (equation_iff ..).mp hv.1
    simp only [E, minusThreeCurve, zero_mul, add_zero, neg_mul, hu] at he
    apply hn
    exact ⟨v, by rw [← sq, he, cubicTrace, sub_eq_add_neg]⟩

private def y8 : F :=
  82784132184742902406611976374283817475915538652053173371854007222633983132083

theorem point_eight : E.Nonsingular 8 y8 := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem missing_488 : ¬ IsSquare (cubicTrace (488 : F) + (bR : F)) := by
  have h : jacobiSym (488^3 - 3*488 + bR) pR = -1 := by
    unfold bR pR
    norm_num
  simpa only [Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat,
    cubicTrace] using ZMod.nonsquare_of_jacobiSym_eq_neg_one h

/-- D₃(8) = 488. Even an arbitrary choice of the output ordinate cannot work. -/
theorem no_cubic : ¬ IsEndomorphismX cubicTrace := by
  apply missing_fibre point_eight
  rw [show cubicTrace (8 : F) = 488 by decide +kernel]
  exact missing_488

theorem missing_two : ¬ IsSquare (cubicTrace (2 : F) + (bR : F)) := by
  rw [show cubicTrace (2 : F) = 2 by decide +kernel, add_comm]
  simpa only [Int.cast_add, Int.cast_ofNat] using
    ZMod.nonsquare_of_jacobiSym_eq_neg_one p256_critical_symbols.2

private theorem generator : E.Nonsingular xR yR := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- Any finite chain whose product contains (p−1)/3 takes x(G) to 2.
This includes additional harmonics before or after the third-index query. -/
theorem no_third_index_chain (ks : List ℕ) (hk : (pR - 1) / 3 ∣ ks.prod) :
    ¬ IsEndomorphismX (fun x => ks.foldl traceFast x) := by
  have hf (js : List ℕ) (x : F) : js.foldl traceFast x = traceFast x js.prod := by
    induction js generalizing x with
    | nil => simp [traceFast, traceLadder]
    | cons i js ih => rw [List.foldl_cons, ih, traceFast_comp_mod, List.prod_cons]
  apply missing_fibre generator
  obtain ⟨r, hr⟩ := hk
  rw [hf, hr, ← traceFast_comp_mod, p256_third_contrast.1, traceFast_two]
  exact missing_two

/-- The integers here are derived from the published field and group orders. -/
def t : ℤ := (pR : ℤ) + 1 - nR
def absDisc : ℤ := 4 * (pR : ℤ) - t^2
def frobeniusNorm (u v : ℤ) : ℤ := u^2 + t*u*v + (pR : ℤ)*v^2

theorem discriminant_product : absDisc =
    3 * 5 * 456597257999 * 1428624589419343516204097 *
      46523541035814968339936406074986559003387 := by decide +kernel

theorem norm_identity (u v : ℤ) :
    4 * frobeniusNorm u v = (2*u + t*v)^2 + absDisc*v^2 := by
  unfold frobeniusNorm absDisc
  ring

/-- Sharp minimum outside the integer subring of the quadratic order. -/
theorem norm_minimum :
    (∀ u v : ℤ, v ≠ 0 → (absDisc + 1) / 4 ≤ frobeniusNorm u v) ∧
    frobeniusNorm (-(t - 1) / 2) 1 = (absDisc + 1) / 4 := by
  refine ⟨?_, by decide +kernel⟩
  intro u v hv
  have hv' : 1 ≤ v^2 := by
    rcases (show v ≤ -1 ∨ 1 ≤ v by omega) with h | h <;> nlinarith
  have h := mul_le_mul_of_nonneg_left hv' (by decide +kernel : 0 ≤ absDisc)
  rw [mul_one] at h
  have hbound : absDisc ≤ 4 * frobeniusNorm u v := by
    rw [norm_identity]
    exact h.trans (le_add_of_nonneg_left (sq_nonneg _))
  have hr : absDisc % 4 = 3 := by decide +kernel
  omega

/-- Below the sharp threshold the quadratic form only represents squares. -/
theorem norm_below_minimum (u v : ℤ) (h : frobeniusNorm u v < (absDisc + 1) / 4) :
    v = 0 ∧ frobeniusNorm u v = u^2 := by
  have hv : v = 0 := by
    by_contra hv
    exact h.not_ge (norm_minimum.1 u v hv)
  exact ⟨hv, by simp [hv, frobeniusNorm]⟩

theorem norm_one_iff (u v : ℤ) :
    frobeniusNorm u v = 1 ↔ v = 0 ∧ (u = 1 ∨ u = -1) := by
  constructor
  · intro h
    obtain ⟨hv, hu⟩ := norm_below_minimum u v (by rw [h]; decide +kernel)
    exact ⟨hv, sq_eq_one_iff.mp (hu.symm.trans h)⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num [frobeniusNorm]

theorem no_norm_three (u v : ℤ) : frobeniusNorm u v ≠ 3 := by
  intro h
  have hu := (norm_below_minimum u v (by rw [h]; decide +kernel)).2.symm.trans h
  have hsmall : -1 ≤ u ∧ u ≤ 1 := by
    constructor
    · by_contra! hn
      have : u ≤ -2 := by omega
      nlinarith
    · by_contra! hn
      have : 2 ≤ u := by omega
      nlinarith
  nlinarith [hsmall.1, hsmall.2]

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.no_cubic
#print axioms CompactDualSpectrum.GridComparison.P256.no_third_index_chain
#print axioms CompactDualSpectrum.GridComparison.P256.discriminant_product
#print axioms CompactDualSpectrum.GridComparison.P256.norm_minimum
#print axioms CompactDualSpectrum.GridComparison.P256.norm_one_iff
#print axioms CompactDualSpectrum.GridComparison.P256.no_norm_three
