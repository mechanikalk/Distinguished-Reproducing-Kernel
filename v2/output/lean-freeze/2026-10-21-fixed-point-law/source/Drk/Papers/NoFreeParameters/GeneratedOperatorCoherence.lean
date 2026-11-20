import Drk.Papers.DistinguishedReproducingKernel.KernelSectionExtension
import Drk.Papers.NoFreeParameters.ProjectiveKernelTransport

/-!
The calculated action on kernel sections determines composition of the same
generated operators on the entire RKHS. The second label map acts first, and
its line factor multiplies the first factor evaluated at the updated label.
No operator-composition identity is supplied as an assumption.

The projective specialization uses an existing kernel realization on a domain
X and label maps represented by the two carrier matrices there. Their product
map and its prescribed line factor are derived from carrier multiplication.
Nonzero chart denominators remain explicit. This does not construct a global
atlas, assert analytic RKHS existence, or identify an arbitrary DRK successor.
There is no dimension, quarter-return, or two-term-return assumption.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.GeneratedOperatorCoherence

open Drk.DRK.KernelSectionExtension

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- The line factor of a composition stays nonzero without a new condition
on the product action. -/
-- Review role: SUPPORT | GeneratedOperatorCoherence.composite_weight_ne_zero
theorem composite_weight_ne_zero (g : X → X) (μ ν : X → ℂ)
    (hμ : ∀ x, μ x ≠ 0) (hν : ∀ x, ν x ≠ 0) (x : X) :
    ν x * μ (g x) ≠ 0 :=
  mul_ne_zero (hν x) (hμ (g x))

/-- Exact weighted covariance for the composite is calculated from the two
individual kernel identities, retaining both line factors. -/
-- Review role: BRIDGE | GeneratedOperatorCoherence.weighted_covariance_comp
theorem weighted_covariance_comp (f g : X → X) (μ ν : X → ℂ)
    (hf : ∀ z w, μ z * star (μ w) * RKHS.kernel H (f z) (f w) 1 =
      RKHS.kernel H z w 1)
    (hg : ∀ z w, ν z * star (ν w) * RKHS.kernel H (g z) (g w) 1 =
      RKHS.kernel H z w 1) (z w : X) :
    (ν z * μ (g z)) * star (ν w * μ (g w)) *
        RKHS.kernel H (f (g z)) (f (g w)) 1 = RKHS.kernel H z w 1 := by
  rw [star_mul]
  calc
    _ = (ν z * star (ν w)) *
        (μ (g z) * star (μ (g w)) * RKHS.kernel H (f (g z)) (f (g w)) 1) := by ring
    _ = _ := by rw [hf, hg]

/-- Agreement on every calculated kernel-section image extends by density
to equality of the full continuous operators. Neither an onto label action
nor an independently supplied operator-composition law is needed. -/
-- Review role: BRIDGE | GeneratedOperatorCoherence.operator_comp
theorem operator_comp (f g : X → X) (μ ν : X → ℂ)
    (hf : ∀ z w, μ z * star (μ w) * RKHS.kernel H (f z) (f w) 1 =
      RKHS.kernel H z w 1)
    (hg : ∀ z w, ν z * star (ν w) * RKHS.kernel H (g z) (g w) 1 =
      RKHS.kernel H z w 1) :
    operator (weightedImages (H := H) (f ∘ g) (fun x => ν x * μ (g x))) =
      (operator (weightedImages (H := H) f μ)).comp
        (operator (weightedImages (H := H) g ν)) := by
  apply operator_unique _
    (weightedImages_gram (f ∘ g) (fun x => ν x * μ (g x))
      (weighted_covariance_comp f g μ ν hf hg))
  intro x
  rw [ContinuousLinearMap.comp_apply, operator_section _ (weightedImages_gram g ν hg)]
  simp only [weightedImages, map_smul]
  rw [operator_section _ (weightedImages_gram f μ hf)]
  simp only [weightedImages, smul_smul, star_mul, Function.comp_apply, mul_comm]

section Projective

open ProjectiveKernelTransport KernelJetCarrier

variable {n : Type*} [Fintype n]

private theorem represented_covariance (compact : Bool) (p : ℕ)
    (coord : X → n → ℂ)
    (hK : ∀ z w, RKHS.kernel H z w 1 = kernel compact p (coord z) (coord w))
    (G : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ) (hG : PreservesForm compact G)
    (f : X → X) (hcoord : ∀ x, coord (f x) = projective G (coord x))
    (hd : ∀ x, denominator G (coord x) ≠ 0) (z w : X) :
    sectionMultiplier compact p (denominator G (coord z)) *
        star (sectionMultiplier compact p (denominator G (coord w))) *
        RKHS.kernel H (f z) (f w) 1 = RKHS.kernel H z w 1 := by
  rw [hK, hK, hcoord, hcoord]
  exact kernel_covariance compact p G hG (coord z) (coord w) (hd z) (hd w)

/-- Two represented full-carrier maps generate the same complete section
operator as their product. The composite chart action and multiplier are
calculated, not extra domain or operator identifications. This applies to
both signed kernels and every determinant degree in arbitrary dimension. -/
-- Review role: BRIDGE | GeneratedOperatorCoherence.projective_operator_comp
theorem projective_operator_comp (compact : Bool) (p : ℕ)
    (coord : X → n → ℂ)
    (hK : ∀ z w, RKHS.kernel H z w 1 = kernel compact p (coord z) (coord w))
    (G J : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ)
    (hG : PreservesForm compact G) (hJ : PreservesForm compact J)
    (f g : X → X)
    (hf : ∀ x, coord (f x) = projective G (coord x))
    (hg : ∀ x, coord (g x) = projective J (coord x))
    (hdG : ∀ x, denominator G (coord x) ≠ 0)
    (hdJ : ∀ x, denominator J (coord x) ≠ 0) :
    (∀ x, coord ((f ∘ g) x) = projective (G * J) (coord x)) ∧
    (∀ x, sectionMultiplier compact p (denominator (G * J) (coord x)) ≠ 0) ∧
    operator (weightedImages (H := H) (f ∘ g)
      (fun x => sectionMultiplier compact p (denominator (G * J) (coord x)))) =
      (operator (weightedImages (H := H) f
        (fun x => sectionMultiplier compact p (denominator G (coord x))))).comp
      (operator (weightedImages (H := H) g
        (fun x => sectionMultiplier compact p (denominator J (coord x))))) := by
  have hmult (x : X) :
      sectionMultiplier compact p (denominator (G * J) (coord x)) =
        sectionMultiplier compact p (denominator J (coord x)) *
          sectionMultiplier compact p (denominator G (coord (g x))) := by
    rw [sectionMultiplier_mul compact p G J (coord x) (hdJ x), hg]
  have hnonzero (d : ℂ) (hd : d ≠ 0) : sectionMultiplier compact p d ≠ 0 := by
    cases compact <;> simp [sectionMultiplier, pow_ne_zero p hd]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [Function.comp_apply, hf, hg,
      projective_mul G J (coord x) (hdJ x) (by rw [← hg]; exact hdG (g x))]
  · intro x
    rw [hmult]
    exact composite_weight_ne_zero g _ _
      (fun x => hnonzero _ (hdG x)) (fun x => hnonzero _ (hdJ x)) x
  · simp_rw [hmult]
    exact operator_comp (H := H) f g
      (fun x => sectionMultiplier compact p (denominator G (coord x)))
      (fun x => sectionMultiplier compact p (denominator J (coord x)))
      (represented_covariance (H := H) compact p coord hK G hG f hf hdG)
      (represented_covariance (H := H) compact p coord hK J hJ g hg hdJ)

end Projective

end Drk.FPL.GeneratedOperatorCoherence
