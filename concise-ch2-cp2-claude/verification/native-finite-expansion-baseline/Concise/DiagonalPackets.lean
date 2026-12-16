import Concise.HermitianCycles
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Diagonal equivalence of Gram packets

The statements are proved for arbitrary complex matrix entries on an arbitrary
label type. Consequently they apply to the source's normalized Gram matrices
without assuming a positive, negative or fixed-rank matrix realization.

Sources in `algebraic/compact-dual-invariants/tex/main.tex`:
* diagonal rescaling preserves cyclic phase, 2809–2821;
* cross-ratio compatibility under diagonal equivalence, 3614–3625;
* cyclic phase compatibility of stable packets, 6298–6306.

The cyclic product here is the unnormalized product of three matrix entries.
It is not the diagonal-normalized invariant `HermitianCycles.omega`.
Geometric phase products and cross-ratio denominators must be nonzero in the
source-facing statements, and the transformed domains are proved legal.
The stable-packet conclusion follows from the stronger arbitrary-matrix
theorem; no stability clause, including the already stated phase condition S5,
is assumed as a substitute for the diagonal-scaling proof.
-/

noncomputable section

namespace Concise.DiagonalPackets

variable {ι : Type*}

def DiagonalRelated (G' G : Matrix ι ι ℂ) (a : ι → ℂ) : Prop :=
  ∀ i j, G' i j = a i * star (a j) * G i j

def cyclicProduct (G : Matrix ι ι ℂ) (i j k : ι) : ℂ :=
  G i j * G j k * G k i

def PhaseDomain (G : Matrix ι ι ℂ) (i j k : ι) : Prop :=
  cyclicProduct G i j k ≠ 0

theorem phaseDomain_iff_entries (G : Matrix ι ι ℂ) (i j k : ι) :
    PhaseDomain G i j k ↔ G i j ≠ 0 ∧ G j k ≠ 0 ∧ G k i ≠ 0 := by
  simp only [PhaseDomain, cyclicProduct, mul_ne_zero_iff, and_assoc]

/-- The exact positive-real factor in the manuscript, before taking arguments.
The scalar-entry equality itself permits vanishing scales and edge values. -/
theorem cyclicProduct_diagonal_factor (G' G : Matrix ι ι ℂ) (a : ι → ℂ)
    (h : DiagonalRelated G' G a) (i j k : ι) :
    cyclicProduct G' i j k =
      (Complex.normSq (a i * a j * a k) : ℂ) * cyclicProduct G i j k := by
  unfold cyclicProduct
  rw [h i j, h j k, h k i]
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [map_mul, Complex.star_def]
  ring

theorem diagonal_factor_positive (a : ι → ℂ) (ha : ∀ i, a i ≠ 0) (i j k : ι) :
    0 < Complex.normSq (a i * a j * a k) :=
  Complex.normSq_pos.mpr (mul_ne_zero (mul_ne_zero (ha i) (ha j)) (ha k))

theorem phaseDomain_diagonal (G' G : Matrix ι ι ℂ) (a : ι → ℂ)
    (h : DiagonalRelated G' G a) (ha : ∀ i, a i ≠ 0) (i j k : ι)
    (hdomain : PhaseDomain G i j k) : PhaseDomain G' i j k := by
  unfold PhaseDomain
  rw [cyclicProduct_diagonal_factor G' G a h i j k]
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (diagonal_factor_positive a ha i j k))) hdomain

/-- `CDI:signed-triangle-and-phase-calculus:proposition:diagonal-rescaling-preserves-cyclic-phase`,
CDI 2809–2821. The nonzero product makes this an equality of defined geometric phases. -/
theorem diagonal_rescaling_preserves_cyclic_phase (G' G : Matrix ι ι ℂ) (a : ι → ℂ)
    (h : DiagonalRelated G' G a) (ha : ∀ i, a i ≠ 0) (i j k : ι)
    (_hdomain : PhaseDomain G i j k) :
    Complex.arg (cyclicProduct G' i j k) = Complex.arg (cyclicProduct G i j k) := by
  rw [cyclicProduct_diagonal_factor G' G a h i j k]
  exact Complex.arg_real_mul _ (diagonal_factor_positive a ha i j k)

/-- `CDI:stable-gram-packets:proposition:cyclic-phase-compatibility`, CDI 6298–6306.
This stronger matrix theorem proves the conclusion for every triple from the
diagonal relation itself; the other stability conditions are not asserted. -/
theorem cyclic_phase_compatibility (Gminus Gplus : Matrix ι ι ℂ) (a : ι → ℂ)
    (h : DiagonalRelated Gminus Gplus a) (ha : ∀ i, a i ≠ 0) :
    ∀ i j k, PhaseDomain Gplus i j k →
      Complex.arg (cyclicProduct Gminus i j k) = Complex.arg (cyclicProduct Gplus i j k) :=
  fun i j k hdomain =>
    diagonal_rescaling_preserves_cyclic_phase Gminus Gplus a h ha i j k hdomain

theorem cyclic_phase_class_compatibility (Gminus Gplus : Matrix ι ι ℂ) (a : ι → ℂ)
    (h : DiagonalRelated Gminus Gplus a) (ha : ∀ i, a i ≠ 0) (i j k : ι)
    (hdomain : PhaseDomain Gplus i j k) :
    (Complex.arg (cyclicProduct Gminus i j k) : Real.Angle) =
      (Complex.arg (cyclicProduct Gplus i j k) : Real.Angle) :=
  congrArg (fun angle : ℝ => (angle : Real.Angle))
    (cyclic_phase_compatibility Gminus Gplus a h ha i j k hdomain)

def crossRatio (G : Matrix ι ι ℂ) (i₁ i₂ i₃ i₄ : ι) : ℂ :=
  (G i₁ i₃ * G i₂ i₄) / (G i₁ i₄ * G i₂ i₃)

def CrossRatioDomain (G : Matrix ι ι ℂ) (i₁ i₂ i₃ i₄ : ι) : Prop :=
  G i₁ i₄ * G i₂ i₃ ≠ 0

theorem crossRatioDomain_diagonal (G' G : Matrix ι ι ℂ) (a : ι → ℂ)
    (h : DiagonalRelated G' G a) (ha : ∀ i, a i ≠ 0) (i₁ i₂ i₃ i₄ : ι)
    (hdomain : CrossRatioDomain G i₁ i₂ i₃ i₄) : CrossRatioDomain G' i₁ i₂ i₃ i₄ := by
  unfold CrossRatioDomain at hdomain ⊢
  rw [h i₁ i₄, h i₂ i₃]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (ha i₁) (star_ne_zero.mpr (ha i₄)))
      (mul_ne_zero_iff.mp hdomain).1)
    (mul_ne_zero (mul_ne_zero (ha i₂) (star_ne_zero.mpr (ha i₃)))
      (mul_ne_zero_iff.mp hdomain).2)

/-- `CDI:compact-dual-cross-ratios:proposition:cross-ratio-compatibility-under-diagonal-equivalence`,
CDI 3614–3625. Only the denominator is required nonzero; a zero numerator is allowed. -/
theorem cross_ratio_compatibility (Gminus Gplus : Matrix ι ι ℂ) (a : ι → ℂ)
    (h : DiagonalRelated Gminus Gplus a) (ha : ∀ i, a i ≠ 0) (i₁ i₂ i₃ i₄ : ι)
    (hdomain : CrossRatioDomain Gplus i₁ i₂ i₃ i₄) :
    crossRatio Gminus i₁ i₂ i₃ i₄ = crossRatio Gplus i₁ i₂ i₃ i₄ := by
  unfold crossRatio
  rw [h i₁ i₃, h i₂ i₄, h i₁ i₄, h i₂ i₃]
  exact HermitianCycles.projective_cancellation_entries
    (Gplus i₁ i₃) (Gplus i₂ i₄) (Gplus i₁ i₄) (Gplus i₂ i₃) hdomain
    (a i₁) (a i₂) (a i₃) (a i₄) (ha i₁) (ha i₂) (ha i₃) (ha i₄)

end Concise.DiagonalPackets
