import PrimePeriodResidue
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polynomial coordinates in a period algebra

Separation in every field image makes the orbit Vandermonde matrix
invertible over the original coefficient ring. This forces all powers
below the period degree to represent distinct coefficient vectors,
and the size bound then gives every element a representation.
-/

namespace CompactDualSpectrum

theorem period_span {A : Type} [CommRing A] [Fintype A] {n d : ℕ} [NeZero n] [CharP A n]
    (σ : A ≃+* A) (α : A) (hcard : Fintype.card A ≤ n ^ d)
    (hsep : ∀ (K : Type) [Field K] (f : A →+* K),
      Function.Injective (fun i : Fin d => f ((σ ^ i.val) α))) (β : A) :
    ∃ c : Fin d → ℕ, β = ∑ j : Fin d, ((c j : ℕ) : A) * α ^ j.val := by
  classical
  let v := fun i : Fin d => (σ ^ i.val) α
  have hunit : IsUnit (Matrix.vandermonde v) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_vandermonde]
    refine IsUnit.prod_univ_iff.mpr fun i => IsUnit.prod_iff.mpr fun j hj => ?_
    apply unit_of_all_field_images
    intro K _ f
    rw [map_sub, sub_ne_zero]
    exact (hsep K f).ne (Finset.mem_Ioi.mp hj).ne'
  let coord (c : Fin d → Fin n) (j : Fin d) : A := (c j).val
  let eval (c : Fin d → Fin n) : A := ∑ j, coord c j * α ^ j.val
  have hval (c : Fin d → Fin n) (i : Fin d) :
      (Matrix.vandermonde v).mulVec (coord c) i = (σ ^ i.val) (eval c) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, eval, map_sum,
      map_mul, map_pow, coord, map_natCast, v, mul_comm]
  have hinj : Function.Injective eval := by
    intro x y hxy
    have he : coord x = coord y := by
      apply Matrix.mulVec_injective_of_isUnit hunit
      funext i
      rw [hval, hval, hxy]
    funext j
    apply Fin.ext
    have hj := congrFun he j
    unfold coord at hj
    rwa [CharP.cast_eq_iff_mod_eq A n,
      Nat.mod_eq_of_lt (x j).isLt, Nat.mod_eq_of_lt (y j).isLt] at hj
  have hsize : Fintype.card (Fin d → Fin n) = Fintype.card A := by
    refine le_antisymm (Fintype.card_le_of_injective eval hinj) ?_
    simpa only [Fintype.card_fun, Fintype.card_fin] using hcard
  obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card eval).mpr ⟨hinj, hsize⟩).2 β
  exact ⟨fun i => (x i).val, hx.symm⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.period_span
