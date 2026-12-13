import PrimeDirect
import PrimeThreeDoubling
import PrimeThreeProjectiveDoubling

/-!
# Three complex coordinates on P-256

The concrete encoders distinguish all points and both intertwine negation
with an explicit matrix. Neither realizes doubling in the indicated model.
Independently, the full family of nonzero scalar maps forces a dimension
bound on any separating encoder in the compact harmonic field.
-/

namespace CompactDualSpectrum.Three

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Direct (FiniteHarmonics)

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

theorem no_cp2_doubling (T : Module.End ℂ (Fin 3 → ℂ)) (hi : Function.Injective T) :
    ¬ ∀ P, Projectivization.map T hi (projectivePoint P) =
      projectivePoint ((2 : ℕ) • P) := by
  intro h
  apply no_projective_doubling T
  intro P
  have he := h P
  rw [projectivePoint, projectivePoint, Projectivization.map_mk,
    Projectivization.mk_eq_mk_iff'] at he
  obtain ⟨t,ht⟩ := he
  refine ⟨t,fun hz => projective_nonzero P (hi ?_),ht.symm⟩
  rw [← ht, hz, zero_smul, map_zero]

/-- Each output can have its own phases, kernel inputs and recursion depth. -/
theorem no_three_affine (v : P256.E.Point → Fin 3 → ℂ)
    (hv : ∀ j, FiniteHarmonics (fun P => v P j))
    (hi : Function.Injective v) : ¬ AffineScalars v := by
  intro h
  exact (by decide : ¬ 4 ≤ (3 : ℕ)) (affine_scalar_min v (fun P j => (hv j).mem P) hi h)

/-- No conic or diagonalization is assumed. The matrix can depend on the scalar,
and the scale may depend on both the point and the scalar. -/
theorem no_three_projective (v : P256.E.Point → Fin 3 → ℂ)
    (hv : ∀ j, FiniteHarmonics (fun P => v P j))
    (hn : ∀ P, v P ≠ 0) (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q) :
    ¬ ProjectiveScalars v := by
  intro h
  exact (by decide : ¬ 5 ≤ (3 : ℕ)) (projective_scalar_min v (fun P j => (hv j).mem P) hn sep h)

/-- The coordinate-field restriction matters. The abstract character
representation uses a noncomputable identification with the scalar field. -/
theorem unrestricted_three :
    ∃ v : P256.E.Point → Fin 3 → ℂ, (∀ P, v P ≠ 0) ∧
      (∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q) ∧
      AffineScalars v ∧ ProjectiveScalars v ∧
      ∃ P j, v P j ∉ Direct.H := by
  obtain ⟨v,hn,sep,acts⟩ := Plane.exists_scalar_model
  have ha : AffineScalars v := by
    intro k hk
    obtain ⟨T,_,h⟩ := acts k hk
    exact ⟨T,0,fun P => by rw [add_zero,h]⟩
  have hp : ProjectiveScalars v := by
    intro k hk
    obtain ⟨T,_,h⟩ := acts k hk
    exact ⟨T,fun P => ⟨1,one_ne_zero,by rw [one_smul,h]⟩⟩
  refine ⟨v,hn,sep,ha,hp,?_⟩
  by_contra! hall
  exact (by decide : ¬ 5 ≤ (3 : ℕ)) (projective_scalar_min v hall hn sep hp)

#print axioms no_cp2_doubling
#print axioms no_three_affine
#print axioms no_three_projective
#print axioms unrestricted_three

end CompactDualSpectrum.Three
