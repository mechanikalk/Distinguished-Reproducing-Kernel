import PrimeSeventyFourier
import PrimeSeventyMoments
import PrimeSeventyPeriod

/-!
# Seventy homogeneous Fourier coordinates

The coefficient table uses only rational powers and integer residues.
Its entries describe exact complex coordinates as sums of powers of
a specified seventieth root of unity with rational weights. The resulting projective points
separate all inputs, and any seventy distinct inputs give independent
representatives. A single linear transformation cannot act as doubling
on this encoding, even up to a nonzero rescaling at each point.
-/

namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- The pair (a,r) represents the summand a ζ^r in coordinate k. -/
def coefficients (p : Direct.Input) (k j : Fin 70) : ℚ × ℕ :=
  (moments p j, j.val * k.val % 70)

noncomputable def vector (P : P256.E.Point) : Fin 70 → ℂ := dft (rawVector P)

theorem vector_exact (P : P256.E.Point) (k : Fin 70) :
    vector P k = ∑ j : Fin 70, ((coefficients (Direct.raw P) k j).1 : ℂ) *
      ζ ^ (coefficients (Direct.raw P) k j).2 := by
  rw [vector, dft_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hp := pow_mod_orderOf ζ (j.val * k.val)
  rw [← primitive.eq_orderOf] at hp
  simp only [coefficients, hp, rawVector]

theorem vector_mem (P : P256.E.Point) (k : Fin 70) : vector P k ∈ extendedField := by
  rw [vector, dft_apply]
  exact extendedField.sum_mem fun j _ =>
    extendedField.mul_mem (native_le_extended (raw_native P j))
      (extendedField.pow_mem (extended_root primitive.pow_eq_one) _)

/-- The identity has the all-ones representative. -/
theorem vector_zero (k : Fin 70) : vector 0 k = 1 := by
  rw [vector, dft_apply, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp [raw_first]
  · intro j _ hj
    have htag : Direct.tag 2 0 = 0 := by simp [Direct.tag, Direct.signed, Direct.raw]
    rw [raw_power, htag, zero_pow (show j.val ≠ 0 from fun h => hj (Fin.ext h)), zero_mul]

theorem vector_nonzero (P : P256.E.Point) : vector P ≠ 0 := by
  intro h
  exact raw_nonzero P (dft_injective (h.trans (map_zero dft).symm))

theorem vector_separates (P Q : P256.E.Point) (s : ℂ) (hs : s ≠ 0)
    (he : vector P = s • vector Q) : P = Q := by
  rw [vector, vector, ← map_smul] at he
  exact raw_separates P Q s hs (dft_injective he)

/-- The projective output belongs to complex projective 69-space. -/
noncomputable def encoded (P : P256.E.Point) : Projectivization ℂ (Fin 70 → ℂ) :=
  Projectivization.mk ℂ (vector P) (vector_nonzero P)

theorem encoded_injective : Function.Injective encoded := by
  intro P Q he
  obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp he
  exact vector_separates P Q s s.ne_zero hs.symm

theorem vector_independent (e : Fin 70 ↪ P256.E.Point) :
    LinearIndependent ℂ (vector ∘ e) :=
  (raw_independent e).map' dft (LinearMap.ker_eq_bot.mpr dft_injective)

theorem vector_spans : Submodule.span ℂ (Set.range vector) = ⊤ := by
  change Submodule.span ℂ (Set.range (dft ∘ rawVector)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, raw_spans, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp dft_injective)

/-- Complex coefficients are unrestricted, including for singular transformations. -/
theorem no_double (T : Module.End ℂ (Fin 70 → ℂ)) :
    ¬ ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (vector P) = s • vector ((2 : ℕ) • P) := by
  intro step
  exact (show ¬ bigPrime ≤ 70 by decide +kernel)
    (extended_bound vector vector_mem vector_nonzero vector_separates T step)

theorem no_double_matrix (B : Matrix (Fin 70) (Fin 70) ℂ) :
    ¬ ∀ P, ∃ s : ℂ, s ≠ 0 ∧ B.mulVec (vector P) = s • vector ((2 : ℕ) • P) :=
  no_double B.mulVecLin

/-- The obstruction stated directly on projective points. -/
theorem no_double_projective (T : Module.End ℂ (Fin 70 → ℂ)) (hT : Function.Injective T) :
    ¬ ∀ P, Projectivization.map T hT (encoded P) = encoded ((2 : ℕ) • P) := by
  intro step
  apply no_double T
  intro P
  have he := step P
  rw [encoded, encoded, Projectivization.map_mk, Projectivization.mk_eq_mk_iff] at he
  obtain ⟨u, hu⟩ := he
  exact ⟨u, u.ne_zero, hu.symm⟩

/-- The same obstruction survives every fixed complex change of basis,
including ones with entries outside the field of the coordinates. -/
theorem no_double_basis (e : (Fin 70 → ℂ) ≃ₗ[ℂ] (Fin 70 → ℂ))
    (T : Module.End ℂ (Fin 70 → ℂ)) :
    ¬ ∀ P, ∃ s : ℂ, s ≠ 0 ∧
      T (e (rawVector P)) = s • e (rawVector ((2 : ℕ) • P)) := by
  intro step
  let S := e.symm.toLinearMap.comp (T.comp e.toLinearMap)
  apply (show ¬ bigPrime ≤ 70 by decide +kernel)
  apply big_bound rawVector raw_native raw_nonzero raw_separates S
  intro P
  obtain ⟨s, hs, h⟩ := step P
  refine ⟨s, hs, ?_⟩
  change e.symm (T (e (rawVector P))) = _
  rw [h, map_smul, e.symm_apply_apply]

#eval ([0, 1, 2] : List (Fin 70)).map
  (coefficients (some (8, Direct.Examples.ordinate)) 37)

#print axioms vector_exact
#print axioms vector_mem
#print axioms vector_zero
#print axioms vector_nonzero
#print axioms vector_separates
#print axioms encoded_injective
#print axioms vector_independent
#print axioms vector_spans
#print axioms no_double
#print axioms no_double_matrix
#print axioms no_double_projective
#print axioms no_double_basis

end CompactDualSpectrum.Seventy
