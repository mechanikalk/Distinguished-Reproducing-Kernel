import Drk.Papers.NoFreeParameters.C7Euler
import Mathlib.Algebra.Module.Torsion.Field

/-!
For a genuine division algebra, a nonzero response vector separates scalars.
Consequently generated-orbit exhaustion identifies the full scalar algebra
without a separate commutation or faithfulness premise.

The generator must belong to this SAME division algebra acting on the response.
An arbitrary matrix generator on a geometric division-algebra module does not
satisfy that identification merely by being linear. The real generated orbit
must exhaust the response; a two-vector span over another field is different.
Octonions are not associative division rings and are not classified here.
-/

noncomputable section
namespace Drk.FPL.GeneratedScalarDivision

section Algebra
variable {D E : Type*} [DivisionRing D] [Algebra ℝ D]
    [AddCommGroup E] [Module D E]

/-- Nonzero-vector scalar cancellation removes the commutation premise for
division algebras. Neither a quadratic nor topology is needed for equality. -/
-- Review role: MAIN | GeneratedScalarDivision.adjoin_eq_top_of_generated_exhaustion
theorem adjoin_eq_top_of_generated_exhaustion (Q : D) (u : E) (hu : u ≠ 0)
    (hexhaust : ∀ v : E, ∃ q ∈ Algebra.adjoin ℝ {Q}, q • u = v) :
    Algebra.adjoin ℝ {Q} = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨b, hb, hab⟩ := hexhaust (a • u)
  have hba : b = a := smul_left_injective D hu hab
  exact hba ▸ hb
end Algebra

section NegativeQuadratic
variable {D E : Type*} [NormedDivisionRing D] [NormedAlgebra ℝ D]
    [AddCommGroup E] [Module D E]

/-- The existing return-generated complex field exhausts a division scalar
algebra when its orbit exhausts a nonzero response. No commutant input remains. -/
-- Review role: MAIN | GeneratedScalarDivision.ambientComplexEquiv
def ambientComplexEquiv (Q : D) {w : ℝ} (hw : 0 < w)
    (hquad : Q * Q = (-(w ^ 2)) • (1 : D)) (u : E) (hu : u ≠ 0)
    (hexhaust : ∀ v : E, ∃ q ∈ Algebra.adjoin ℝ {Q}, q • u = v) : D ≃ₐ[ℝ] ℂ :=
  (Subalgebra.topEquiv.symm.trans
    (Subalgebra.equivOfEq _ _
      (adjoin_eq_top_of_generated_exhaustion Q u hu hexhaust).symm)).trans
    (C7Euler.generatedComplexEquiv Q hw hquad)

/-- Connect the shorter division-algebra proof to C7 on the same generated
response. No statement about arbitrary evaluated-image absorbers is made. -/
-- Review role: BRIDGE | GeneratedScalarDivision.ambientComplexEquivOfC7
def ambientComplexEquivOfC7 (Q : D) {w : ℝ} (hw : 0 < w)
    (hquad : Q * Q = (-(w ^ 2)) • (1 : D)) (u : E) (hu : u ≠ 0)
    (hC7 : letI := C7Euler.complexAction (E := E) Q hw hquad
      (C7Euler.generatedResponse Q hw hquad u).C7) : D ≃ₐ[ℝ] ℂ :=
  ambientComplexEquiv Q hw hquad u hu
    ((C7Euler.c7_iff_generated_exhaustion Q hw hquad u).mp hC7)

/-- Scalar real dimensions other than two cannot satisfy these same
division-algebra reconstruction conditions. -/
-- Review role: BRIDGE | GeneratedScalarDivision.finrank_eq_two
theorem finrank_eq_two (Q : D) {w : ℝ} (hw : 0 < w)
    (hquad : Q * Q = (-(w ^ 2)) • (1 : D)) (u : E) (hu : u ≠ 0)
    (hexhaust : ∀ v : E, ∃ q ∈ Algebra.adjoin ℝ {Q}, q • u = v) :
    Module.finrank ℝ D = 2 :=
  (ambientComplexEquiv Q hw hquad u hu hexhaust).toLinearEquiv.finrank_eq.trans
    Complex.finrank_real_complex
end NegativeQuadratic
end Drk.FPL.GeneratedScalarDivision
