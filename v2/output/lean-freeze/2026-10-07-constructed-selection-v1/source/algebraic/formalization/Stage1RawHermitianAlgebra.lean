import Mathlib.Data.Complex.Basic

/-!
# Stage 1 Raw Hermitian Algebra

This file is a Lean-facing prototype for the algebraic CH2 calculus.  It does
not formalize complex hyperbolic geometry yet.  Instead it isolates the raw
Hermitian identities that should later sit underneath the projective CH2
wrappers:

* two-point pair numerator and denominator scaling;
* Hermitian quadrance as a cleared Gram determinant;
* orthogonality gives quadrance value one;
* cyclic triple-product scaling;
* three-point Hermitian Gram determinant expansion.

The convention here matches the manuscript: the Hermitian form is linear in
the first argument and conjugate-linear in the second.
-/

namespace Drk
namespace UniversalHermitianClosureGeometryCH2

universe u

open Complex

/-- A raw Hermitian form with explicit scalar action.

This is intentionally lighter than a full inner-product-space structure.  It is
enough for the scale-invariance identities that make the projective calculus
work. -/
structure RawHermitianForm where
  V : Type u
  smul : Complex -> V -> V
  h : V -> V -> Complex
  h_smul_left : ∀ (lam : Complex) (z w : V), h (smul lam z) w = lam * h z w
  h_smul_right : ∀ (mu : Complex) (z w : V), h z (smul mu w) = star mu * h z w
  hermitian : ∀ z w : V, h w z = star (h z w)

namespace RawHermitianForm

variable (H : RawHermitianForm)

/-- The positive-real scalar weight associated to a complex projective rescaling,
recorded as a complex number for algebraic cancellation. -/
def scalarWeight (lam : Complex) : Complex :=
  lam * star lam

/-- The two-point Hermitian Gram numerator `h(z,w) h(w,z)`. -/
def pairNumerator (z w : H.V) : Complex :=
  H.h z w * H.h w z

/-- The two-point Hermitian Gram denominator `h(z,z) h(w,w)`. -/
def pairDenominator (z w : H.V) : Complex :=
  H.h z z * H.h w w

/-- The two-by-two Hermitian Gram determinant. -/
def gramDet2 (z w : H.V) : Complex :=
  H.pairDenominator z w - H.pairNumerator z w

/-- The raw pair modulus quotient.  Projective wrappers later add the non-null
domain assumptions needed for geometric use. -/
noncomputable def pairEta (z w : H.V) : Complex :=
  H.pairNumerator z w / H.pairDenominator z w

/-- Hermitian quadrance in cleared Gram-determinant form.  On the non-null
domain this is equivalent to `1 - pairEta`. -/
noncomputable def quadrance (z w : H.V) : Complex :=
  H.gramDet2 z w / H.pairDenominator z w

/-- Cyclic triple product with the standard Cartan sign convention. -/
def tripleProduct (z₁ z₂ z₃ : H.V) : Complex :=
  - (H.h z₁ z₂ * H.h z₂ z₃ * H.h z₃ z₁)

/-- The unsigned cyclic triple product. -/
def tau (z₁ z₂ z₃ : H.V) : Complex :=
  H.h z₁ z₂ * H.h z₂ z₃ * H.h z₃ z₁

/-- Hermitian cross-ratio numerator. -/
def crossRatioNumerator (a b c d : H.V) : Complex :=
  H.h c a * H.h d b

/-- Hermitian cross-ratio denominator. -/
def crossRatioDenominator (a b c d : H.V) : Complex :=
  H.h d a * H.h c b

/-- Hermitian cross ratio. -/
noncomputable def crossRatio (a b c d : H.V) : Complex :=
  H.crossRatioNumerator a b c d / H.crossRatioDenominator a b c d

/-- The ordinary expanded `3 x 3` determinant of the Hermitian Gram matrix. -/
def gramDet3Expanded (z₁ z₂ z₃ : H.V) : Complex :=
  H.h z₁ z₁ * H.h z₂ z₂ * H.h z₃ z₃
    + H.h z₁ z₂ * H.h z₂ z₃ * H.h z₃ z₁
    + H.h z₁ z₃ * H.h z₂ z₁ * H.h z₃ z₂
    - H.h z₁ z₃ * H.h z₂ z₂ * H.h z₃ z₁
    - H.h z₁ z₂ * H.h z₂ z₁ * H.h z₃ z₃
    - H.h z₁ z₁ * H.h z₂ z₃ * H.h z₃ z₂

/-- The Hermitian diagonal value. -/
def diagonal (z : H.V) : Complex :=
  H.h z z

/-- The real diagonal readout used for negative/positive CH2 strata. -/
def diagonalReal (z : H.V) : ℝ :=
  Complex.re (H.diagonal z)

/-- Negative representative, the raw-vector version of a point in `P(V_-)`. -/
structure NegativeRepresentative where
  vec : H.V
  diagonal_neg : H.diagonalReal vec < 0

/-- Positive representative, the raw-vector version of a positive pole. -/
structure PositiveRepresentative where
  vec : H.V
  diagonal_pos : 0 < H.diagonalReal vec

theorem pairNumerator_smul (lam mu : Complex) (z w : H.V) :
    H.pairNumerator (H.smul lam z) (H.smul mu w) =
      (lam * star lam) * (mu * star mu) * H.pairNumerator z w := by
  simp [pairNumerator, H.h_smul_left, H.h_smul_right]
  ring

theorem pairDenominator_smul (lam mu : Complex) (z w : H.V) :
    H.pairDenominator (H.smul lam z) (H.smul mu w) =
      (lam * star lam) * (mu * star mu) * H.pairDenominator z w := by
  simp [pairDenominator, H.h_smul_left, H.h_smul_right]
  ring

theorem pairEta_smul_of_scale_ne_zero (lam mu : Complex) (z w : H.V)
    (hscale : (lam * star lam) * (mu * star mu) ≠ 0) :
    H.pairEta (H.smul lam z) (H.smul mu w) = H.pairEta z w := by
  rw [pairEta, pairNumerator_smul, pairDenominator_smul]
  exact mul_div_mul_left (H.pairNumerator z w) (H.pairDenominator z w) hscale

theorem pairEta_smul_of_weights_ne_zero (lam mu : Complex) (z w : H.V)
    (hlam : scalarWeight lam ≠ 0) (hmu : scalarWeight mu ≠ 0) :
    H.pairEta (H.smul lam z) (H.smul mu w) = H.pairEta z w :=
  H.pairEta_smul_of_scale_ne_zero lam mu z w
    (by simpa [scalarWeight] using mul_ne_zero hlam hmu)

theorem gramDet2_smul (lam mu : Complex) (z w : H.V) :
    H.gramDet2 (H.smul lam z) (H.smul mu w) =
      (lam * star lam) * (mu * star mu) * H.gramDet2 z w := by
  simp [gramDet2, pairDenominator_smul, pairNumerator_smul]
  ring

theorem quadrance_smul_of_scale_ne_zero (lam mu : Complex) (z w : H.V)
    (hscale : (lam * star lam) * (mu * star mu) ≠ 0) :
    H.quadrance (H.smul lam z) (H.smul mu w) = H.quadrance z w := by
  rw [quadrance, gramDet2_smul, pairDenominator_smul]
  exact mul_div_mul_left (H.gramDet2 z w) (H.pairDenominator z w) hscale

theorem quadrance_smul_of_weights_ne_zero (lam mu : Complex) (z w : H.V)
    (hlam : scalarWeight lam ≠ 0) (hmu : scalarWeight mu ≠ 0) :
    H.quadrance (H.smul lam z) (H.smul mu w) = H.quadrance z w :=
  H.quadrance_smul_of_scale_ne_zero lam mu z w
    (by simpa [scalarWeight] using mul_ne_zero hlam hmu)

theorem quadrance_eq_gramDet2_div (z w : H.V) :
    H.quadrance z w = H.gramDet2 z w / H.pairDenominator z w := by
  rfl

/-- The two-point numerator is symmetric. -/
theorem pairNumerator_comm (z w : H.V) :
    H.pairNumerator z w = H.pairNumerator w z := by
  simp [pairNumerator]
  ring

/-- The two-point denominator is symmetric. -/
theorem pairDenominator_comm (z w : H.V) :
    H.pairDenominator z w = H.pairDenominator w z := by
  simp [pairDenominator]
  ring

/-- The two-by-two Hermitian Gram determinant is symmetric in the two inputs. -/
theorem gramDet2_comm (z w : H.V) :
    H.gramDet2 z w = H.gramDet2 w z := by
  simp [gramDet2, pairDenominator_comm, pairNumerator_comm]

/-- The raw pair modulus is symmetric. -/
theorem pairEta_comm (z w : H.V) :
    H.pairEta z w = H.pairEta w z := by
  simp [pairEta, pairNumerator_comm, pairDenominator_comm]

/-- Hermitian quadrance is symmetric. -/
theorem quadrance_comm (z w : H.V) :
    H.quadrance z w = H.quadrance w z := by
  simp [quadrance, gramDet2_comm, pairDenominator_comm]

/-- On the non-null pair domain, Hermitian quadrance is `1 - eta`. -/
theorem quadrance_eq_one_sub_pairEta {z w : H.V}
    (hden : H.pairDenominator z w ≠ 0) :
    H.quadrance z w = 1 - H.pairEta z w := by
  rw [quadrance, pairEta, gramDet2]
  calc
    (H.pairDenominator z w - H.pairNumerator z w) /
        H.pairDenominator z w =
        H.pairDenominator z w / H.pairDenominator z w -
          H.pairNumerator z w / H.pairDenominator z w := by
      exact sub_div (H.pairDenominator z w)
        (H.pairNumerator z w) (H.pairDenominator z w)
    _ = 1 - H.pairNumerator z w / H.pairDenominator z w := by
      rw [div_self hden]

/-- On the non-null pair domain, pair modulus plus quadrance is one. -/
theorem pairEta_add_quadrance_eq_one {z w : H.V}
    (hden : H.pairDenominator z w ≠ 0) :
    H.pairEta z w + H.quadrance z w = 1 := by
  rw [H.quadrance_eq_one_sub_pairEta hden]
  ring

theorem quadrance_eq_one_of_orthogonal {z w : H.V}
    (hzw : H.h z w = 0) (hden : H.pairDenominator z w ≠ 0) :
    H.quadrance z w = 1 := by
  rw [quadrance, gramDet2, pairNumerator, hzw, zero_mul, sub_zero]
  exact div_self hden

theorem quadrance_eq_zero_iff_gramDet2_eq_zero {z w : H.V}
    (hden : H.pairDenominator z w ≠ 0) :
    H.quadrance z w = 0 ↔ H.gramDet2 z w = 0 := by
  rw [quadrance]
  constructor
  · intro hq
    exact (div_eq_zero_iff.mp hq).resolve_right hden
  · intro hdet
    simp [hdet]

theorem tripleProduct_smul (lam₁ lam₂ lam₃ : Complex) (z₁ z₂ z₃ : H.V) :
    H.tripleProduct (H.smul lam₁ z₁) (H.smul lam₂ z₂) (H.smul lam₃ z₃) =
      ((lam₁ * star lam₁) * (lam₂ * star lam₂) * (lam₃ * star lam₃)) *
        H.tripleProduct z₁ z₂ z₃ := by
  simp [tripleProduct, H.h_smul_left, H.h_smul_right]
  ring

/-- The Cartan triple product is invariant under cyclic permutation. -/
theorem tripleProduct_cyclic (z₁ z₂ z₃ : H.V) :
    H.tripleProduct z₂ z₃ z₁ =
      H.tripleProduct z₁ z₂ z₃ := by
  simp [tripleProduct]
  ring

/-- Reversing the cyclic orientation conjugates the triple product. -/
theorem tripleProduct_reverse_eq_star (z₁ z₂ z₃ : H.V) :
    H.tripleProduct z₃ z₂ z₁ =
      star (H.tripleProduct z₁ z₂ z₃) := by
  unfold tripleProduct
  rw [H.hermitian z₂ z₃, H.hermitian z₁ z₂, H.hermitian z₃ z₁]
  simp [star_mul]
  ring

theorem tau_reverse_eq_star_tau (z₁ z₂ z₃ : H.V) :
    H.h z₁ z₃ * H.h z₃ z₂ * H.h z₂ z₁ =
      star (H.tau z₁ z₂ z₃) := by
  rw [H.hermitian z₃ z₁, H.hermitian z₂ z₃, H.hermitian z₁ z₂]
  simp [tau, star_mul]
  ring

theorem tripleProduct_mul_star (z₁ z₂ z₃ : H.V) :
    H.tripleProduct z₁ z₂ z₃ * star (H.tripleProduct z₁ z₂ z₃) =
      H.pairNumerator z₁ z₂ *
        H.pairNumerator z₂ z₃ *
        H.pairNumerator z₃ z₁ := by
  unfold tripleProduct pairNumerator
  rw [H.hermitian z₁ z₂, H.hermitian z₂ z₃, H.hermitian z₃ z₁]
  simp [star_mul]
  ring

theorem gramDet3Expanded_eq_pair_tau_reverse (z₁ z₂ z₃ : H.V) :
    H.gramDet3Expanded z₁ z₂ z₃ =
      H.h z₁ z₁ * H.h z₂ z₂ * H.h z₃ z₃
      - H.h z₁ z₁ * H.pairNumerator z₂ z₃
      - H.h z₂ z₂ * H.pairNumerator z₁ z₃
      - H.h z₃ z₃ * H.pairNumerator z₁ z₂
      + H.tau z₁ z₂ z₃
      + H.h z₁ z₃ * H.h z₃ z₂ * H.h z₂ z₁ := by
  simp [gramDet3Expanded, pairNumerator, tau]
  ring

theorem gramDet3Expanded_eq_pair_tau (z₁ z₂ z₃ : H.V) :
    H.gramDet3Expanded z₁ z₂ z₃ =
      H.h z₁ z₁ * H.h z₂ z₂ * H.h z₃ z₃
      - H.h z₁ z₁ * H.pairNumerator z₂ z₃
      - H.h z₂ z₂ * H.pairNumerator z₁ z₃
      - H.h z₃ z₃ * H.pairNumerator z₁ z₂
      + H.tau z₁ z₂ z₃
      + star (H.tau z₁ z₂ z₃) := by
  rw [gramDet3Expanded_eq_pair_tau_reverse]
  rw [tau_reverse_eq_star_tau]

theorem crossRatioNumerator_smul
    (lam_a lam_b lam_c lam_d : Complex) (a b c d : H.V) :
    H.crossRatioNumerator
        (H.smul lam_a a) (H.smul lam_b b) (H.smul lam_c c) (H.smul lam_d d) =
      ((lam_c * star lam_a) * (lam_d * star lam_b)) *
        H.crossRatioNumerator a b c d := by
  simp [crossRatioNumerator, H.h_smul_left, H.h_smul_right]
  ring

theorem crossRatioDenominator_smul
    (lam_a lam_b lam_c lam_d : Complex) (a b c d : H.V) :
    H.crossRatioDenominator
        (H.smul lam_a a) (H.smul lam_b b) (H.smul lam_c c) (H.smul lam_d d) =
      ((lam_d * star lam_a) * (lam_c * star lam_b)) *
        H.crossRatioDenominator a b c d := by
  simp [crossRatioDenominator, H.h_smul_left, H.h_smul_right]
  ring

/-- Swapping the last two cross-ratio entries exchanges numerator and
denominator. -/
theorem crossRatioNumerator_swap_cd (a b c d : H.V) :
    H.crossRatioNumerator a b d c =
      H.crossRatioDenominator a b c d := by
  rfl

/-- Swapping the last two cross-ratio entries exchanges denominator and
numerator. -/
theorem crossRatioDenominator_swap_cd (a b c d : H.V) :
    H.crossRatioDenominator a b d c =
      H.crossRatioNumerator a b c d := by
  rfl

/-- Swapping the first two cross-ratio entries exchanges numerator and
denominator. -/
theorem crossRatioNumerator_swap_ab (a b c d : H.V) :
    H.crossRatioNumerator b a c d =
      H.crossRatioDenominator a b c d := by
  simp [crossRatioNumerator, crossRatioDenominator]
  ring

/-- Swapping the first two cross-ratio entries exchanges denominator and
numerator. -/
theorem crossRatioDenominator_swap_ab (a b c d : H.V) :
    H.crossRatioDenominator b a c d =
      H.crossRatioNumerator a b c d := by
  simp [crossRatioNumerator, crossRatioDenominator]
  ring

/-- Swapping both endpoint pairs preserves the cross-ratio numerator. -/
theorem crossRatioNumerator_swap_ab_cd (a b c d : H.V) :
    H.crossRatioNumerator b a d c =
      H.crossRatioNumerator a b c d := by
  simp [crossRatioNumerator]
  ring

/-- Swapping both endpoint pairs preserves the cross-ratio denominator. -/
theorem crossRatioDenominator_swap_ab_cd (a b c d : H.V) :
    H.crossRatioDenominator b a d c =
      H.crossRatioDenominator a b c d := by
  simp [crossRatioDenominator]
  ring

/-- Exchanging the two ordered endpoint pairs conjugates the cross-ratio
numerator. -/
theorem crossRatioNumerator_pair_swap_eq_star (a b c d : H.V) :
    H.crossRatioNumerator c d a b =
      star (H.crossRatioNumerator a b c d) := by
  unfold crossRatioNumerator
  rw [star_mul]
  rw [← H.hermitian c a, ← H.hermitian d b]
  ring

/-- Exchanging the two ordered endpoint pairs conjugates the cross-ratio
denominator. -/
theorem crossRatioDenominator_pair_swap_eq_star (a b c d : H.V) :
    H.crossRatioDenominator c d a b =
      star (H.crossRatioDenominator a b c d) := by
  unfold crossRatioDenominator
  rw [star_mul]
  rw [← H.hermitian d a, ← H.hermitian c b]

theorem crossRatio_smul_of_scale_ne_zero
    (lam_a lam_b lam_c lam_d : Complex) (a b c d : H.V)
    (hscale : ((lam_c * star lam_a) * (lam_d * star lam_b)) ≠ 0) :
    H.crossRatio
        (H.smul lam_a a) (H.smul lam_b b) (H.smul lam_c c) (H.smul lam_d d) =
      H.crossRatio a b c d := by
  rw [crossRatio, crossRatioNumerator_smul, crossRatioDenominator_smul]
  have hscale_eq :
      ((lam_d * star lam_a) * (lam_c * star lam_b)) =
        ((lam_c * star lam_a) * (lam_d * star lam_b)) := by
    ring
  rw [hscale_eq]
  exact mul_div_mul_left
    (H.crossRatioNumerator a b c d) (H.crossRatioDenominator a b c d) hscale

/-- On the nonzero numerator and denominator subdomain, swapping the last two
entries inverts the Hermitian cross ratio. -/
theorem crossRatio_mul_swap_cd_eq_one
    {a b c d : H.V}
    (hnum : H.crossRatioNumerator a b c d ≠ 0)
    (hden : H.crossRatioDenominator a b c d ≠ 0) :
    H.crossRatio a b c d * H.crossRatio a b d c = 1 := by
  rw [crossRatio, crossRatio]
  rw [H.crossRatioNumerator_swap_cd a b c d,
    H.crossRatioDenominator_swap_cd a b c d]
  set N := H.crossRatioNumerator a b c d
  set D := H.crossRatioDenominator a b c d
  change N ≠ 0 at hnum
  change D ≠ 0 at hden
  rw [div_eq_mul_inv, div_eq_mul_inv]
  rw [mul_assoc]
  nth_rewrite 2 [← mul_assoc]
  rw [inv_mul_cancel₀ hden]
  simp [hnum]

/-- On the nonzero numerator and denominator subdomain, swapping the first two
entries inverts the Hermitian cross ratio. -/
theorem crossRatio_mul_swap_ab_eq_one
    {a b c d : H.V}
    (hnum : H.crossRatioNumerator a b c d ≠ 0)
    (hden : H.crossRatioDenominator a b c d ≠ 0) :
    H.crossRatio a b c d * H.crossRatio b a c d = 1 := by
  rw [crossRatio, crossRatio]
  rw [H.crossRatioNumerator_swap_ab a b c d,
    H.crossRatioDenominator_swap_ab a b c d]
  set N := H.crossRatioNumerator a b c d
  set D := H.crossRatioDenominator a b c d
  change N ≠ 0 at hnum
  change D ≠ 0 at hden
  rw [div_eq_mul_inv, div_eq_mul_inv]
  rw [mul_assoc]
  nth_rewrite 2 [← mul_assoc]
  rw [inv_mul_cancel₀ hden]
  simp [hnum]

/-- Exchanging the two ordered endpoint pairs conjugates the Hermitian cross
ratio. -/
theorem crossRatio_pair_swap_eq_star (a b c d : H.V) :
    H.crossRatio c d a b =
      star (H.crossRatio a b c d) := by
  rw [crossRatio, crossRatio]
  rw [H.crossRatioNumerator_pair_swap_eq_star a b c d,
    H.crossRatioDenominator_pair_swap_eq_star a b c d]
  simp [div_eq_mul_inv, star_mul]
  ring

/-- Swapping both endpoint pairs preserves the Hermitian cross ratio. -/
theorem crossRatio_swap_ab_cd (a b c d : H.V) :
    H.crossRatio b a d c =
      H.crossRatio a b c d := by
  rw [crossRatio, crossRatio]
  rw [H.crossRatioNumerator_swap_ab_cd a b c d,
    H.crossRatioDenominator_swap_ab_cd a b c d]

theorem diagonal_smul (lam : Complex) (z : H.V) :
    H.diagonal (H.smul lam z) = scalarWeight lam * H.diagonal z := by
  simp [diagonal, scalarWeight, H.h_smul_left, H.h_smul_right]
  ring

/-- A positive pole with a negative point lying in its polar hyperplane.  This
is the raw representative version of a point on a complex geodesic. -/
structure PositivePoleGeodesicPoint where
  pole : H.PositiveRepresentative
  point : H.NegativeRepresentative
  polar_incidence : H.h point.vec pole.vec = 0

/-- A minimal phase-equivalence relation for triple products.

The scale is existentially stored.  The later finite-field and analytic complex
versions can refine this to a positive real/involution-fixed unit when the
carrier interface has that vocabulary. -/
def PhaseEquivalent (x y : Complex) : Prop :=
  ∃ scale : Complex, scale ≠ 0 ∧ y = scale * x

/-- A representative triple for the Hermitian triple-product phase datum. -/
structure TripleRepresentative where
  z₁ : H.V
  z₂ : H.V
  z₃ : H.V

namespace TripleRepresentative

variable {H}

/-- Triple product read from a representative triple. -/
def value (T : H.TripleRepresentative) : Complex :=
  H.tripleProduct T.z₁ T.z₂ T.z₃

/-- `U` is obtained from `T` by independently rescaling the three
representatives with nonzero scalar weights. -/
def RescaledFrom (U T : H.TripleRepresentative) : Prop :=
  ∃ lam₁ lam₂ lam₃ : Complex,
    scalarWeight lam₁ ≠ 0 ∧
    scalarWeight lam₂ ≠ 0 ∧
    scalarWeight lam₃ ≠ 0 ∧
    U.z₁ = H.smul lam₁ T.z₁ ∧
    U.z₂ = H.smul lam₂ T.z₂ ∧
    U.z₃ = H.smul lam₃ T.z₃

theorem phaseEquivalent_of_rescaledFrom {T U : H.TripleRepresentative}
    (hUT : U.RescaledFrom T) :
    PhaseEquivalent T.value U.value := by
  rcases hUT with ⟨lam₁, lam₂, lam₃, h₁, h₂, h₃, hz₁, hz₂, hz₃⟩
  refine ⟨(scalarWeight lam₁ * scalarWeight lam₂ * scalarWeight lam₃), ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero h₁ h₂) h₃
  · unfold value
    rw [hz₁, hz₂, hz₃]
    rw [RawHermitianForm.tripleProduct_smul]
    simp [scalarWeight]

end TripleRepresentative

/-- A non-null representative pair for pair invariants.  The nonzero
denominator is the algebraic domain condition for `eta_H` and `q_H`. -/
structure PairRepresentative where
  left : H.V
  right : H.V
  denominator_ne_zero : H.pairDenominator left right ≠ 0

namespace PairRepresentative

variable {H}

/-- Pair modulus read from a non-null representative pair. -/
noncomputable def eta (P : H.PairRepresentative) : Complex :=
  H.pairEta P.left P.right

/-- Hermitian quadrance read from a non-null representative pair. -/
noncomputable def quadrance (P : H.PairRepresentative) : Complex :=
  H.quadrance P.left P.right

/-- `Q` is obtained from `P` by independently rescaling the two representatives
by nonzero projective scalar weights. -/
def RescaledFrom (Q P : H.PairRepresentative) : Prop :=
  ∃ lam mu : Complex,
    scalarWeight lam ≠ 0 ∧
    scalarWeight mu ≠ 0 ∧
    Q.left = H.smul lam P.left ∧
    Q.right = H.smul mu P.right

theorem eta_eq_of_rescaledFrom {P Q : H.PairRepresentative}
    (hPQ : Q.RescaledFrom P) :
    Q.eta = P.eta := by
  rcases hPQ with ⟨lam, mu, hlam, hmu, hleft, hright⟩
  simp [eta, hleft, hright, RawHermitianForm.pairEta_smul_of_weights_ne_zero,
    hlam, hmu]

theorem quadrance_eq_of_rescaledFrom {P Q : H.PairRepresentative}
    (hPQ : Q.RescaledFrom P) :
    Q.quadrance = P.quadrance := by
  rcases hPQ with ⟨lam, mu, hlam, hmu, hleft, hright⟩
  simp [quadrance, hleft, hright, RawHermitianForm.quadrance_smul_of_weights_ne_zero,
    hlam, hmu]

theorem quadrance_eq_zero_iff_gramDet2_eq_zero (P : H.PairRepresentative) :
    P.quadrance = 0 ↔ H.gramDet2 P.left P.right = 0 :=
  H.quadrance_eq_zero_iff_gramDet2_eq_zero P.denominator_ne_zero

theorem quadrance_eq_one_sub_eta (P : H.PairRepresentative) :
    P.quadrance = 1 - P.eta :=
  H.quadrance_eq_one_sub_pairEta P.denominator_ne_zero

theorem eta_add_quadrance_eq_one (P : H.PairRepresentative) :
    P.eta + P.quadrance = 1 :=
  H.pairEta_add_quadrance_eq_one P.denominator_ne_zero

end PairRepresentative

/-- A representative quadruple for the Hermitian cross ratio. -/
structure CrossRatioRepresentative where
  a : H.V
  b : H.V
  c : H.V
  d : H.V
  denominator_ne_zero : H.crossRatioDenominator a b c d ≠ 0

namespace CrossRatioRepresentative

variable {H}

/-- Cross ratio read from a representative quadruple. -/
noncomputable def value (X : H.CrossRatioRepresentative) : Complex :=
  H.crossRatio X.a X.b X.c X.d

/-- Swap the last two entries of a cross-ratio representative when the original
numerator is nonzero. -/
def swapCD (X : H.CrossRatioRepresentative)
    (hnum : H.crossRatioNumerator X.a X.b X.c X.d ≠ 0) :
    H.CrossRatioRepresentative where
  a := X.a
  b := X.b
  c := X.d
  d := X.c
  denominator_ne_zero := by
    rw [H.crossRatioDenominator_swap_cd X.a X.b X.c X.d]
    exact hnum

/-- Swap the first two entries of a cross-ratio representative when the
original numerator is nonzero. -/
def swapAB (X : H.CrossRatioRepresentative)
    (hnum : H.crossRatioNumerator X.a X.b X.c X.d ≠ 0) :
    H.CrossRatioRepresentative where
  a := X.b
  b := X.a
  c := X.c
  d := X.d
  denominator_ne_zero := by
    rw [H.crossRatioDenominator_swap_ab X.a X.b X.c X.d]
    exact hnum

/-- Exchange the two ordered endpoint pairs of a cross-ratio representative. -/
def pairSwap (X : H.CrossRatioRepresentative) :
    H.CrossRatioRepresentative where
  a := X.c
  b := X.d
  c := X.a
  d := X.b
  denominator_ne_zero := by
    rw [H.crossRatioDenominator_pair_swap_eq_star X.a X.b X.c X.d]
    intro hstar
    apply X.denominator_ne_zero
    have h := congrArg star hstar
    simpa using h

/-- Swap both endpoint pairs of a cross-ratio representative. -/
def doubleSwap (X : H.CrossRatioRepresentative) :
    H.CrossRatioRepresentative where
  a := X.b
  b := X.a
  c := X.d
  d := X.c
  denominator_ne_zero := by
    rw [H.crossRatioDenominator_swap_ab_cd X.a X.b X.c X.d]
    exact X.denominator_ne_zero

/-- `Y` is obtained from `X` by independently rescaling all four representatives
with a nonzero total cross-ratio scale weight. -/
def RescaledFrom (Y X : H.CrossRatioRepresentative) : Prop :=
  ∃ lam_a lam_b lam_c lam_d : Complex,
    ((lam_c * star lam_a) * (lam_d * star lam_b)) ≠ 0 ∧
    Y.a = H.smul lam_a X.a ∧
    Y.b = H.smul lam_b X.b ∧
    Y.c = H.smul lam_c X.c ∧
    Y.d = H.smul lam_d X.d

theorem value_eq_of_rescaledFrom {X Y : H.CrossRatioRepresentative}
    (hYX : Y.RescaledFrom X) :
    Y.value = X.value := by
  rcases hYX with ⟨lam_a, lam_b, lam_c, lam_d, hscale, ha, hb, hc, hd⟩
  unfold value
  rw [ha, hb, hc, hd]
  exact H.crossRatio_smul_of_scale_ne_zero
    lam_a lam_b lam_c lam_d X.a X.b X.c X.d hscale

/-- A cross-ratio representative times its last-two-entry swap has value one
on the nonzero numerator subdomain. -/
theorem value_mul_swapCD_eq_one
    (X : H.CrossRatioRepresentative)
    (hnum : H.crossRatioNumerator X.a X.b X.c X.d ≠ 0) :
    X.value * (X.swapCD hnum).value = 1 :=
  H.crossRatio_mul_swap_cd_eq_one hnum X.denominator_ne_zero

/-- A cross-ratio representative times its first-two-entry swap has value one
on the nonzero numerator subdomain. -/
theorem value_mul_swapAB_eq_one
    (X : H.CrossRatioRepresentative)
    (hnum : H.crossRatioNumerator X.a X.b X.c X.d ≠ 0) :
    X.value * (X.swapAB hnum).value = 1 :=
  H.crossRatio_mul_swap_ab_eq_one hnum X.denominator_ne_zero

/-- Exchanging the two ordered endpoint pairs conjugates the representative
cross-ratio value. -/
theorem value_pairSwap_eq_star (X : H.CrossRatioRepresentative) :
    X.pairSwap.value = star X.value :=
  H.crossRatio_pair_swap_eq_star X.a X.b X.c X.d

/-- Swapping both endpoint pairs preserves the representative cross-ratio
value. -/
theorem value_doubleSwap_eq (X : H.CrossRatioRepresentative) :
    X.doubleSwap.value = X.value :=
  H.crossRatio_swap_ab_cd X.a X.b X.c X.d

end CrossRatioRepresentative

/-- A null representative for the Hermitian boundary.  In the eventual CH2
specialization these represent points of `P(V_0)`. -/
structure NullRepresentative where
  vec : H.V
  is_null : H.h vec vec = 0

namespace NullRepresentative

variable {H}

/-- Boundary null incidence. -/
def Incident (ξ η : H.NullRepresentative) : Prop :=
  H.h ξ.vec η.vec = 0

/-- The boundary triple product read from null representatives. -/
def tripleProduct (ξ₁ ξ₂ ξ₃ : H.NullRepresentative) : Complex :=
  H.tripleProduct ξ₁.vec ξ₂.vec ξ₃.vec

/-- The boundary cross ratio read from null representatives. -/
noncomputable def crossRatio
    (ξ₁ ξ₂ ξ₃ ξ₄ : H.NullRepresentative) : Complex :=
  H.crossRatio ξ₁.vec ξ₂.vec ξ₃.vec ξ₄.vec

end NullRepresentative

/-- A positive pole with a null point lying in its polar hyperplane.  This is
the raw representative version of a boundary chain point. -/
structure PositivePoleBoundaryChainPoint where
  pole : H.PositiveRepresentative
  boundaryPoint : H.NullRepresentative
  polar_incidence : H.h boundaryPoint.vec pole.vec = 0

/-- Boundary contact-spread data read from four null representatives.

The final field is intentionally abstract at this raw stage: it records the
extra contact-volume or residue witness needed by a chosen boundary
normalization without prescribing any downstream application package. -/
structure BoundaryContactSpread where
  ξ₁ : H.NullRepresentative
  ξ₂ : H.NullRepresentative
  ξ₃ : H.NullRepresentative
  ξ₄ : H.NullRepresentative
  crossRatioDenominator_ne_zero :
    H.crossRatioDenominator ξ₁.vec ξ₂.vec ξ₃.vec ξ₄.vec ≠ 0
  contactResidueWitness : Type u
  contactResidue : contactResidueWitness

namespace BoundaryContactSpread

variable {H}

/-- The cross-ratio component of boundary contact spread. -/
noncomputable def crossRatioValue (B : H.BoundaryContactSpread) : Complex :=
  H.crossRatio B.ξ₁.vec B.ξ₂.vec B.ξ₃.vec B.ξ₄.vec

/-- The triple-product component of boundary contact spread. -/
def tripleProductValue (B : H.BoundaryContactSpread) : Complex :=
  H.tripleProduct B.ξ₁.vec B.ξ₂.vec B.ξ₃.vec

/-- A boundary incidence flag available inside the contact-spread package. -/
def firstPairIncident (B : H.BoundaryContactSpread) : Prop :=
  NullRepresentative.Incident B.ξ₁ B.ξ₂

end BoundaryContactSpread

end RawHermitianForm

end UniversalHermitianClosureGeometryCH2
end Drk
