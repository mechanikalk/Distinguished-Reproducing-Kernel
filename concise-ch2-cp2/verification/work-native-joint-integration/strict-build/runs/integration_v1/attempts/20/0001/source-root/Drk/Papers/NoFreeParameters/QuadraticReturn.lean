-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The quadratic periodic return test in the later FPL working manuscript.
The generated real algebra has dimension two and an actual positive return
period. A complex scalar structure is a conclusion, not a premise.
Connecting these premises and cyclic exhaustion to the DRK datum is separate.
-/

noncomputable section
namespace Drk.FPL.QuadraticReturn

open Algebra

-- Make continuity use the same real scalar action as the algebra characters.
local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

section Algebraic

variable {A : Type*} [CommRing A] [Algebra ℝ A] [Nontrivial A]
    [FiniteDimensional ℝ A]

omit [FiniteDimensional ℝ A] in
-- Review role: SUPPORT | QuadraticReturn.generator_independent
theorem generator_independent (Q : A) (hdim : Module.finrank ℝ A = 2)
    (hgen : Algebra.adjoin ℝ {Q} = ⊤) : LinearIndependent ℝ ![1, Q] := by
  rw [LinearIndependent.pair_iff' one_ne_zero]
  intro r hr
  have hbot : Algebra.adjoin ℝ {Q} ≤ ⊥ := by
    apply Algebra.adjoin_le
    intro x hx
    have hxQ : x = Q := Set.mem_singleton_iff.mp hx
    rw [hxQ, ← hr]
    exact (⊥ : Subalgebra ℝ A).smul_mem (Subalgebra.one_mem _) r
  have heq : (⊥ : Subalgebra ℝ A) = ⊤ := top_le_iff.mp (hgen ▸ hbot)
  have hdim1 := (Subalgebra.bot_eq_top_iff_finrank_eq_one).mp heq
  omega

omit [FiniteDimensional ℝ A] in
-- Review role: SUPPORT | QuadraticReturn.generator_spans
theorem generator_spans (Q : A) (hdim : Module.finrank ℝ A = 2)
    (hgen : Algebra.adjoin ℝ {Q} = ⊤) : Submodule.span ℝ ({1, Q} : Set A) = ⊤ := by
  have h := (generator_independent Q hdim hgen).span_eq_top_of_card_eq_finrank
    (by simpa using hdim.symm)
  simpa only [Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] using h

omit [FiniteDimensional ℝ A] in
-- Review role: SUPPORT | QuadraticReturn.exists_quadratic_relation
theorem exists_quadratic_relation (Q : A) (hdim : Module.finrank ℝ A = 2)
    (hgen : Algebra.adjoin ℝ {Q} = ⊤) :
    ∃ a b : ℝ, Q * Q = a • 1 + b • Q := by
  have hm : Q * Q ∈ Submodule.span ℝ ({1, Q} : Set A) := by
    rw [generator_spans Q hdim hgen]
    exact Submodule.mem_top
  obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.mp hm
  exact ⟨a, b, h.symm⟩

/-- Coordinates in the generated algebra, without imposing a sign on its relation. -/
-- Review role: SUPPORT | QuadraticReturn.presentationEquiv
def presentationEquiv (Q : A) (hdim : Module.finrank ℝ A = 2)
    (hspan : Submodule.span ℝ ({1, Q} : Set A) = ⊤)
    {a b : ℝ} (hquad : Q * Q = a • 1 + b • Q) :
    QuadraticAlgebra ℝ a b ≃ₐ[ℝ] A := by
  let f : QuadraticAlgebra ℝ a b →ₐ[ℝ] A := QuadraticAlgebra.lift ⟨Q, hquad⟩
  have hsurj : Function.Surjective f := by
    intro x
    have hx : x ∈ Submodule.span ℝ ({1, Q} : Set A) := by rw [hspan]; trivial
    obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp hx
    exact ⟨⟨r, s⟩, hrs⟩
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((QuadraticAlgebra.finrank_eq_two (R := ℝ) (a := a) (b := b)).trans hdim.symm)
      (f := f.toLinearMap)).mpr hsurj
  exact AlgEquiv.ofBijective f ⟨hinj, hsurj⟩

omit [Nontrivial A] in
-- Review role: SUPPORT | QuadraticReturn.presentationEquiv_generator
theorem presentationEquiv_generator (Q : A) (hdim : Module.finrank ℝ A = 2)
    (hspan : Submodule.span ℝ ({1, Q} : Set A) = ⊤)
    {a b : ℝ} (hquad : Q * Q = a • 1 + b • Q) :
    presentationEquiv Q hdim hspan hquad (QuadraticAlgebra.omega : QuadraticAlgebra ℝ a b)
      = Q := by
  change (0 : ℝ) • (1 : A) + (1 : ℝ) • Q = Q
  simp

omit [Nontrivial A] in
/-- Every scalar root gives a character of this same generated algebra. -/
-- Review role: SUPPORT | QuadraticReturn.exists_character
theorem exists_character {B : Type*} [CommRing B] [Algebra ℝ B]
    (Q : A) (hdim : Module.finrank ℝ A = 2)
    (hspan : Submodule.span ℝ ({1, Q} : Set A) = ⊤)
    {a b : ℝ} (hquad : Q * Q = a • 1 + b • Q)
    (r : B) (hroot : r * r = a • 1 + b • r) :
    ∃ f : A →ₐ[ℝ] B, f Q = r := by
  let e := presentationEquiv Q hdim hspan hquad
  let f : A →ₐ[ℝ] B := (QuadraticAlgebra.lift ⟨r, hroot⟩).comp e.symm.toAlgHom
  refine ⟨f, ?_⟩
  change (QuadraticAlgebra.lift ⟨r, hroot⟩) (e.symm Q) = r
  rw [← presentationEquiv_generator Q hdim hspan hquad, e.symm_apply_apply]
  change (0 : ℝ) • (1 : B) + (1 : ℝ) • r = r
  simp

end Algebraic

section Analytic

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [Nontrivial A] [FiniteDimensional ℝ A] [CompleteSpace A]

omit [Nontrivial A] [FiniteDimensional ℝ A] [CompleteSpace A] in
/-- The exponential of a square-zero element has exactly its two initial terms. -/
-- Review role: SUPPORT | QuadraticReturn.exp_of_square_zero
theorem exp_of_square_zero (x : A) (hx : x ^ 2 = 0) : NormedSpace.exp x = 1 + x := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) (fun n hn => by
    have hn2 : 2 ≤ n := by simpa using hn
    rw [pow_eq_zero_of_le hn2 hx, smul_zero])]
  simp [Finset.sum_range_succ]

omit [Nontrivial A] in
-- Review role: SUPPORT | QuadraticReturn.real_character_generator_zero
theorem real_character_generator_zero (Q : A) {τ : ℝ} (hτ : 0 < τ)
    (hperiod : NormedSpace.exp (τ • Q) = 1) (f : A →ₐ[ℝ] ℝ) : f Q = 0 := by
  have hf := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f
    f.toLinearMap.continuous_of_finiteDimensional (τ • Q)
    (by simp [NormedSpace.expSeries_radius_eq_top])
  rw [hperiod, map_one, map_smul, ← Real.exp_eq_exp_ℝ] at hf
  have hz : τ * f Q = 0 := by simpa only [smul_eq_mul, Real.exp_eq_one_iff] using hf.symm
  exact (mul_eq_zero.mp hz).resolve_left hτ.ne'

omit [Nontrivial A] in
-- Review role: SUPPORT | QuadraticReturn.real_root_zero
theorem real_root_zero (Q : A) (hdim : Module.finrank ℝ A = 2)
    (hspan : Submodule.span ℝ ({1, Q} : Set A) = ⊤)
    {a b : ℝ} (hquad : Q * Q = a • 1 + b • Q)
    {τ : ℝ} (hτ : 0 < τ) (hperiod : NormedSpace.exp (τ • Q) = 1)
    {r : ℝ} (hroot : r * r = a + b * r) : r = 0 := by
  obtain ⟨f, hf⟩ := exists_character Q hdim hspan hquad r (by simpa using hroot)
  rw [← hf]
  exact real_character_generator_zero Q hτ hperiod f

/-- Periodicity excludes both real split roots and the repeated nilpotent root. -/
-- Review role: SUPPORT | QuadraticReturn.discriminant_negative
theorem discriminant_negative (Q : A) (hdim : Module.finrank ℝ A = 2)
    (hgen : Algebra.adjoin ℝ {Q} = ⊤)
    {a b : ℝ} (hquad : Q * Q = a • 1 + b • Q)
    {τ : ℝ} (hτ : 0 < τ) (hperiod : NormedSpace.exp (τ • Q) = 1) :
    b ^ 2 + 4 * a < 0 := by
  by_contra hn
  have hd : 0 ≤ b ^ 2 + 4 * a := le_of_not_gt hn
  have hs := Real.sq_sqrt hd
  have hspan := generator_spans Q hdim hgen
  have hp : (b + Real.sqrt (b ^ 2 + 4 * a)) / 2 = 0 :=
    real_root_zero Q hdim hspan hquad hτ hperiod (by nlinarith)
  have hm : (b - Real.sqrt (b ^ 2 + 4 * a)) / 2 = 0 :=
    real_root_zero Q hdim hspan hquad hτ hperiod (by nlinarith)
  have hb : b = 0 := by linarith
  have ha : a = 0 := by nlinarith
  have hsq : (τ • Q) ^ 2 = 0 := by
    rw [smul_pow, show Q ^ 2 = Q * Q from pow_two Q, hquad, ha, hb]
    simp
  have hzero : τ • Q = 0 := by
    have he := exp_of_square_zero (τ • Q) hsq
    rw [hperiod] at he
    exact (add_eq_left.mp he.symm)
  have hQ : Q = 0 := (smul_eq_zero.mp hzero).resolve_left hτ.ne'
  have hi := (LinearIndependent.pair_iff' (one_ne_zero : (1 : A) ≠ 0)).mp
    (generator_independent Q hdim hgen) 0
  exact hi (by simpa using hQ.symm)

/-- The nonreal roots have zero real part: the linear coefficient vanishes,
and the remaining constant coefficient is strictly negative. -/
-- Review role: SUPPORT | QuadraticReturn.coefficients_of_periodic_return
theorem coefficients_of_periodic_return (Q : A) (hdim : Module.finrank ℝ A = 2)
    (hgen : Algebra.adjoin ℝ {Q} = ⊤)
    {a b : ℝ} (hquad : Q * Q = a • 1 + b • Q)
    {τ : ℝ} (hτ : 0 < τ) (hperiod : NormedSpace.exp (τ • Q) = 1) :
    b = 0 ∧ a < 0 := by
  have hd := discriminant_negative Q hdim hgen hquad hτ hperiod
  let w : ℝ := Real.sqrt (-a - b ^ 2 / 4)
  have hw2 : w ^ 2 = -a - b ^ 2 / 4 := Real.sq_sqrt (by linarith)
  let z : ℂ := ⟨b / 2, w⟩
  have hroot : z * z = a • 1 + b • z := by
    apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im] <;> nlinarith
  obtain ⟨f, hf⟩ := exists_character Q hdim (generator_spans Q hdim hgen) hquad z hroot
  have hm := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f
    f.toLinearMap.continuous_of_finiteDimensional (τ • Q)
    (by simp [NormedSpace.expSeries_radius_eq_top])
  rw [hperiod, map_one, map_smul, hf, ← Complex.exp_eq_exp_ℂ] at hm
  have hn := congrArg norm hm
  rw [norm_one, Complex.norm_exp] at hn
  have hz : (τ • z).re = 0 := (Real.exp_eq_one_iff _).mp hn.symm
  have hb : b = 0 := by
    have ht : τ * (b / 2) = 0 := by simpa [z] using hz
    have hb2 := (mul_eq_zero.mp ht).resolve_left hτ.ne'
    linarith
  exact ⟨hb, by rw [hb] at hd; nlinarith⟩

omit [CompleteSpace A] in
/-- A negative quadratic relation constructs the complex algebra. This algebraic
step can also be used when the relation comes from metric preservation. -/
-- Review role: SUPPORT | QuadraticReturn.complex_classification_of_negative_relation
theorem complex_classification_of_negative_relation (Q : A)
    (hdim : Module.finrank ℝ A = 2)
    (hgen : Algebra.adjoin ℝ {Q} = ⊤)
    {a : ℝ} (hquad : Q * Q = a • 1 + (0 : ℝ) • Q) (ha : a < 0) :
    ∃ w : ℝ, 0 < w ∧ ∃ e : A ≃ₐ[ℝ] ℂ, e Q = (w : ℂ) * Complex.I := by
  let w : ℝ := Real.sqrt (-a)
  have hw : 0 < w := Real.sqrt_pos.mpr (neg_pos.mpr ha)
  have hw2 : w ^ 2 = -a := Real.sq_sqrt (le_of_lt (neg_pos.mpr ha))
  have hroot : ((w : ℂ) * Complex.I) * ((w : ℂ) * Complex.I) =
      a • (1 : ℂ) + (0 : ℝ) • ((w : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    nlinarith
  obtain ⟨f, hf⟩ := exists_character Q hdim (generator_spans Q hdim hgen) hquad
    ((w : ℂ) * Complex.I) hroot
  have hsurj : Function.Surjective f := by
    intro z
    refine ⟨z.re • 1 + (z.im / w) • Q, ?_⟩
    rw [map_add, map_smul, map_one, map_smul, hf]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hw.ne']
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdim.trans Complex.finrank_real_complex.symm) (f := f.toLinearMap)).mpr hsurj
  exact ⟨w, hw, AlgEquiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

/-- The complex scalar algebra is constructed from quadratic generation and
periodicity. The positive frequency and the image of Q fix its orientation. -/
-- Review role: ALTERNATIVE | QuadraticReturn.complex_classification
theorem complex_classification (Q : A) (hdim : Module.finrank ℝ A = 2)
    (hgen : Algebra.adjoin ℝ {Q} = ⊤)
    {τ : ℝ} (hτ : 0 < τ) (hperiod : NormedSpace.exp (τ • Q) = 1) :
    ∃ w : ℝ, 0 < w ∧ ∃ e : A ≃ₐ[ℝ] ℂ, e Q = (w : ℂ) * Complex.I := by
  obtain ⟨a, b, hquad⟩ := exists_quadratic_relation Q hdim hgen
  obtain ⟨hb, ha⟩ := coefficients_of_periodic_return Q hdim hgen hquad hτ hperiod
  subst b
  exact complex_classification_of_negative_relation Q hdim hgen hquad ha

end Analytic
end Drk.FPL.QuadraticReturn
