import Drk.Papers.NoFreeParameters.GeneratedScalarDivision

open Drk.FPL GeneratedScalarDivision

#print axioms adjoin_eq_top_of_generated_exhaustion
#print axioms ambientComplexEquiv
#print axioms ambientComplexEquivOfC7
#print axioms finrank_eq_two

-- The noncommutative division-ring interface does not request hcomm or a
-- separately supplied faithful action.
example {D E : Type*} [DivisionRing D] [Algebra ℝ D]
    [AddCommGroup E] [Module D E]
    (Q : D) (u : E) (hu : u ≠ 0)
    (hexhaust : ∀ v : E, ∃ q ∈ Algebra.adjoin ℝ {Q}, q • u = v) :
    Algebra.adjoin ℝ {Q} = ⊤ :=
  adjoin_eq_top_of_generated_exhaustion Q u hu hexhaust

example {D E : Type*} [NormedDivisionRing D] [NormedAlgebra ℝ D]
    [AddCommGroup E] [Module D E]
    (Q : D) {w : ℝ} (hw : 0 < w)
    (hquad : Q * Q = (-(w ^ 2)) • (1 : D)) (u : E) (hu : u ≠ 0)
    (hexhaust : ∀ v : E, ∃ q ∈ Algebra.adjoin ℝ {Q}, q • u = v)
    (hdim : Module.finrank ℝ D = 4) : False := by
  have htwo := finrank_eq_two Q hw hquad u hu hexhaust
  omega

private theorem complex_exhaustion (z : ℂ) :
    ∃ q ∈ Algebra.adjoin ℝ {Complex.I}, q • (1 : ℂ) = z := by
  refine ⟨z.re • (1 : ℂ) + z.im • Complex.I, ?_, ?_⟩
  · exact Subalgebra.add_mem _
      (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _)
  · change (z.re • (1 : ℂ) + z.im • Complex.I) * 1 = z
    apply Complex.ext <;> simp [Complex.real_smul]

example : Nonempty (ℂ ≃ₐ[ℝ] ℂ) :=
  ⟨ambientComplexEquiv Complex.I (by norm_num : (0 : ℝ) < 1)
    (by simp) (1 : ℂ) one_ne_zero complex_exhaustion⟩
