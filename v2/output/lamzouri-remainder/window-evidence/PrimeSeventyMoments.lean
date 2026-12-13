import PrimeDirectCode
import PrimeTransportCard
import PrimeTightObstruction
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Seventy homogeneous coordinates from the signed second response

The powers from zero through sixty-nine put each point on the affine chart
of a rational normal curve. The leading coordinate fixes the representative.
Any seventy distinct points give an invertible Vandermonde matrix.
-/

namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- Exact rational moments evaluated directly from the point coordinates. -/
def moments (p : Direct.Input) (j : Fin 70) : ℚ :=
  (Direct.signed 2 p) ^ j.val

noncomputable def rawVector (P : P256.E.Point) (j : Fin 70) : ℂ :=
  (moments (Direct.raw P) j : ℂ)

theorem raw_power (P : P256.E.Point) (j : Fin 70) :
    rawVector P j = Direct.tag 2 P ^ j.val := by
  rw [rawVector, moments, Rat.cast_pow, Direct.tag]

theorem raw_first (P : P256.E.Point) : rawVector P 0 = 1 := by
  rw [raw_power, Fin.val_zero, pow_zero]

theorem raw_nonzero (P : P256.E.Point) : rawVector P ≠ 0 := by
  intro he
  exact one_ne_zero ((raw_first P).symm.trans (congrFun he 0))

theorem raw_separates (P Q : P256.E.Point) (s : ℂ) (hs : s ≠ 0)
    (he : rawVector P = s • rawVector Q) : P = Q := by
  have h0 := congrFun he 0
  rw [raw_first, Pi.smul_apply, raw_first, smul_eq_mul, mul_one] at h0
  have h1 := congrFun he 1
  rw [Pi.smul_apply, smul_eq_mul, raw_power, raw_power,
    show (1 : Fin 70).val = 1 from rfl, pow_one, pow_one] at h1
  apply Direct.tag_injective 2
  apply mul_left_cancel₀ hs
  rw [← h1, ← h0, one_mul]

theorem raw_native (P : P256.E.Point) (j : Fin 70) : rawVector P j ∈ Tight.nativeField := by
  simp [rawVector]

theorem raw_neg (P : P256.E.Point) (j : Fin 70) :
    rawVector (-P) j = (-1 : ℂ) ^ j.val * rawVector P j := by
  rw [raw_power, raw_power, Direct.tag, Direct.tag, Direct.signed_neg, Rat.cast_neg,
    ← mul_pow, neg_one_mul]

/-- The Vandermonde determinant separates every choice of seventy points. -/
theorem raw_independent (e : Fin 70 ↪ P256.E.Point) :
    LinearIndependent ℂ (rawVector ∘ e) := by
  have h : Function.Injective (Direct.tag 2 ∘ e) :=
    (Direct.tag_injective 2).comp e.injective
  have he : rawVector ∘ e = (Matrix.vandermonde (Direct.tag 2 ∘ e)).row := by
    funext i j
    exact raw_power (e i) j
  rw [he]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr h)

theorem raw_spans : Submodule.span ℂ (Set.range rawVector) = ⊤ := by
  letI := Transport.finite_curve
  letI := Fintype.ofFinite P256.E.Point
  have hn : Fintype.card (Fin 70) ≤ Fintype.card P256.E.Point := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Transport.card_points]
    decide +kernel
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn
  apply top_unique
  rw [← (raw_independent e).span_eq_top_of_card_eq_finrank (by simp)]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, rfl⟩

#print axioms raw_nonzero
#print axioms raw_separates
#print axioms raw_native
#print axioms raw_neg
#print axioms raw_independent
#print axioms raw_spans

end CompactDualSpectrum.Seventy
