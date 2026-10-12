import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Finite rank from the SAME real evaluation family and sampling measure.
Parseval's norm identity integrates each orthonormal section to one. A single
integrable envelope for every finite orthonormal family therefore bounds its
cardinality, and a Hilbert-basis argument derives finite dimensionality of the
whole section carrier. No finite carrier, value dimension, scalar field other
than R, or compactness-to-envelope implication is assumed.

The envelope and the measure/metric identification are explicit analytic
inputs. The optional value-space conclusion uses the SAME origin evaluation
and its calculated nonzero coisometry constant; it does not identify a value
fiber or supply such a constant for a general reproductive candidate.
-/
noncomputable section
namespace Drk.FPL.CompactEvaluationRank
open MeasureTheory Filter

variable {X H V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Integrating the finite evaluation-energy sum gives the exact cardinality. -/
-- Review role: MAIN | CompactEvaluationRank.orthonormal_card_le_integral
theorem orthonormal_card_le_integral
    (μ : Measure X) (E : X → H →L[ℝ] V) (γ : X → ℝ)
    (hγ : Integrable γ μ)
    (hint : ∀ u : H, Integrable (fun x => ‖E x u‖^2) μ)
    (hparseval : ∀ u : H, (∫ x, ‖E x u‖^2 ∂μ) = ‖u‖^2)
    {n : ℕ} (e : Fin n → H) (he : Orthonormal ℝ e)
    (hbound : ∀ᵐ x ∂μ, ∑ j, ‖E x (e j)‖^2 ≤ γ x) :
    (n : ℝ) ≤ ∫ x, γ x ∂μ := by
  have hi : Integrable (fun x => ∑ j, ‖E x (e j)‖^2) μ :=
    integrable_finset_sum _ (fun j _ => hint (e j))
  have hsum : (∫ x, ∑ j, ‖E x (e j)‖^2 ∂μ) = (n : ℝ) := by
    rw [integral_finset_sum _ (fun j _ => hint (e j))]
    simp [hparseval, he.norm_eq_one]
  rw [← hsum]
  exact integral_mono_ae hi hγ hbound

/-- A uniform bound on all finite orthonormal families rules out an infinite
Hilbert basis; finite dimensionality is a conclusion, not an indexed-carrier
assumption. -/
-- Review role: MAIN | CompactEvaluationRank.finiteDimensional_of_envelope
theorem finiteDimensional_of_envelope [CompleteSpace H]
    (μ : Measure X) (E : X → H →L[ℝ] V) (γ : X → ℝ)
    (hγ : Integrable γ μ)
    (hint : ∀ u : H, Integrable (fun x => ‖E x u‖^2) μ)
    (hparseval : ∀ u : H, (∫ x, ‖E x u‖^2 ∂μ) = ‖u‖^2)
    (hbound : ∀ n (e : Fin n → H), Orthonormal ℝ e →
      ∀ᵐ x ∂μ, ∑ j, ‖E x (e j)‖^2 ≤ γ x) : FiniteDimensional ℝ H := by
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ H
  have hf : Finite ι := by
    by_contra hn
    haveI : Infinite ι := not_finite_iff_infinite.mp hn
    obtain ⟨n, hn⟩ := exists_nat_gt (∫ x, γ x ∂μ)
    let e : Fin n → H := fun j => b (Infinite.natEmbedding ι j.val)
    have he : Orthonormal ℝ e := b.orthonormal.comp
      (fun j : Fin n => Infinite.natEmbedding ι j.val)
      ((Infinite.natEmbedding ι).injective.comp Fin.val_injective)
    have hle := orthonormal_card_le_integral μ E γ hγ hint hparseval e he (hbound n e he)
    exact (not_le_of_gt hn) hle
  letI : Fintype ι := Fintype.ofFinite ι
  exact b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite

/-- The inferred whole-space dimension obeys the same integral bound. -/
-- Review role: MAIN | CompactEvaluationRank.finrank_le_integral
theorem finrank_le_integral [CompleteSpace H]
    (μ : Measure X) (E : X → H →L[ℝ] V) (γ : X → ℝ)
    (hγ : Integrable γ μ)
    (hint : ∀ u : H, Integrable (fun x => ‖E x u‖^2) μ)
    (hparseval : ∀ u : H, (∫ x, ‖E x u‖^2 ∂μ) = ‖u‖^2)
    (hbound : ∀ n (e : Fin n → H), Orthonormal ℝ e →
      ∀ᵐ x ∂μ, ∑ j, ‖E x (e j)‖^2 ≤ γ x) :
    (Module.finrank ℝ H : ℝ) ≤ ∫ x, γ x ∂μ := by
  letI := finiteDimensional_of_envelope μ E γ hγ hint hparseval hbound
  let b := stdOrthonormalBasis ℝ H
  exact orthonormal_card_le_integral μ E γ hγ hint hparseval b b.orthonormal
    (hbound _ b b.orthonormal)

/-- A nonzero evaluation coisometry constant supplies surjectivity by its
actual adjoint; no value-space rank is postulated. -/
-- Review role: MAIN | CompactEvaluationRank.origin_surjective
theorem origin_surjective [CompleteSpace H] [CompleteSpace V]
    (E₀ : H →L[ℝ] V) (d : ℝ) (hd : d ≠ 0)
    (hcoiso : E₀ ∘L E₀.adjoint = d • ContinuousLinearMap.id ℝ V) :
    Function.Surjective E₀ := by
  intro v
  refine ⟨d⁻¹ • E₀.adjoint v, ?_⟩
  have he : E₀ (E₀.adjoint v) = d • v :=
    congrArg (fun T : V →L[ℝ] V => T v) hcoiso
  rw [map_smul, he, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- The same measure identifies a finite section carrier; the same origin
map then identifies a finite value carrier. -/
-- Review role: MAIN | CompactEvaluationRank.finite_value_of_same_origin
theorem finite_value_of_same_origin [CompleteSpace H] [CompleteSpace V]
    (μ : Measure X) (E : X → H →L[ℝ] V) (γ : X → ℝ)
    (hγ : Integrable γ μ)
    (hint : ∀ u : H, Integrable (fun x => ‖E x u‖^2) μ)
    (hparseval : ∀ u : H, (∫ x, ‖E x u‖^2 ∂μ) = ‖u‖^2)
    (hbound : ∀ n (e : Fin n → H), Orthonormal ℝ e →
      ∀ᵐ x ∂μ, ∑ j, ‖E x (e j)‖^2 ≤ γ x)
    (x₀ : X) (d : ℝ) (hd : d ≠ 0)
    (hcoiso : E x₀ ∘L (E x₀).adjoint = d • ContinuousLinearMap.id ℝ V) :
    FiniteDimensional ℝ V := by
  letI := finiteDimensional_of_envelope μ E γ hγ hint hparseval hbound
  exact Module.Finite.of_surjective (E x₀).toLinearMap
    (origin_surjective (E x₀) d hd hcoiso)

end Drk.FPL.CompactEvaluationRank
