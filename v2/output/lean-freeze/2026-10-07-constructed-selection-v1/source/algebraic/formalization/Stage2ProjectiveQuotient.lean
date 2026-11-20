import Mathlib.Data.Complex.Basic

/-!
# Stage 2 Projective Quotient Prototype

Stage 1 proves that the Hermitian pair, quadrance, triple-product, and
cross-ratio expressions are invariant under nonzero projective rescaling.
This file adds the missing quotient infrastructure: a scalar-action law strong
enough to make projective equivalence an actual `Setoid`, plus stable
negative/null/positive strata.

The file is intentionally still a prototype.  It keeps the carrier abstract
and records only the scalar-action and diagonal-sign laws needed for
projective descent.
-/

namespace Drk
namespace UniversalHermitianClosureGeometryCH2

universe u

open Complex

/-- The positive-real scalar weight associated to complex rescaling, recorded
as a complex scalar. -/
def scalarWeight (lam : Complex) : Complex :=
  lam * star lam

/-- The real readout of the scalar weight. -/
def scalarWeightReal (lam : Complex) : ℝ :=
  Complex.re (scalarWeight lam)

theorem star_ne_zero_of_ne_zero {z : Complex} (hz : z ≠ 0) :
    star z ≠ 0 := by
  intro hstar
  apply hz
  have h := congrArg star hstar
  simpa using h

theorem scalarWeight_ne_zero_of_ne_zero {lam : Complex} (hlam : lam ≠ 0) :
    scalarWeight lam ≠ 0 :=
  mul_ne_zero hlam (star_ne_zero_of_ne_zero hlam)

theorem ne_zero_of_scalarWeight_ne_zero {lam : Complex}
    (hweight : scalarWeight lam ≠ 0) :
    lam ≠ 0 := by
  intro hlam
  apply hweight
  simp [scalarWeight, hlam]

theorem scalarWeight_one_ne_zero : scalarWeight 1 ≠ 0 := by
  simp [scalarWeight]

theorem scalarWeight_inv_ne_zero {lam : Complex}
    (hweight : scalarWeight lam ≠ 0) :
    scalarWeight lam⁻¹ ≠ 0 :=
  scalarWeight_ne_zero_of_ne_zero
    (inv_ne_zero (ne_zero_of_scalarWeight_ne_zero hweight))

theorem scalarWeight_mul_ne_zero {lam mu : Complex}
    (hlam : scalarWeight lam ≠ 0) (hmu : scalarWeight mu ≠ 0) :
    scalarWeight (lam * mu) ≠ 0 :=
  scalarWeight_ne_zero_of_ne_zero
    (mul_ne_zero (ne_zero_of_scalarWeight_ne_zero hlam)
      (ne_zero_of_scalarWeight_ne_zero hmu))

theorem scalarWeight_mul (lam mu : Complex) :
    scalarWeight (lam * mu) = scalarWeight lam * scalarWeight mu := by
  simp [scalarWeight, star_mul]
  ring

theorem star_scalarWeight (lam : Complex) :
    star (scalarWeight lam) = scalarWeight lam := by
  simp [scalarWeight, star_mul]

theorem scalarWeight_inv_mul {lam : Complex}
    (hlam : scalarWeight lam ≠ 0) :
    scalarWeight lam⁻¹ * scalarWeight lam = 1 := by
  have hlam0 : lam ≠ 0 := ne_zero_of_scalarWeight_ne_zero hlam
  have hmul : scalarWeight (lam⁻¹ * lam) =
      scalarWeight lam⁻¹ * scalarWeight lam :=
    scalarWeight_mul lam⁻¹ lam
  have hscale : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam0
  rw [← hmul, hscale]
  simp [scalarWeight]

/-- A Hermitian carrier with enough scalar-action laws to build projective
quotients and stable sign strata. -/
structure ProjectiveHermitianForm where
  V : Type u
  smul : Complex -> V -> V
  h : V -> V -> Complex
  h_smul_left : ∀ (lam : Complex) (z w : V), h (smul lam z) w = lam * h z w
  h_smul_right : ∀ (mu : Complex) (z w : V), h z (smul mu w) = star mu * h z w
  hermitian : ∀ z w : V, h w z = star (h z w)
  smul_one : ∀ z : V, smul 1 z = z
  smul_mul : ∀ (lam mu : Complex) (z : V),
    smul lam (smul mu z) = smul (lam * mu) z
  diagonalReal_smul : ∀ (lam : Complex) (z : V),
    Complex.re (h (smul lam z) (smul lam z)) =
      scalarWeightReal lam * Complex.re (h z z)
  scalarWeightReal_pos_of_ne_zero :
    ∀ {lam : Complex}, scalarWeight lam ≠ 0 -> 0 < scalarWeightReal lam

namespace ProjectiveHermitianForm

variable (H : ProjectiveHermitianForm)

/-- Hermitian diagonal. -/
def diagonal (z : H.V) : Complex :=
  H.h z z

/-- Real diagonal readout for sign strata. -/
def diagonalReal (z : H.V) : ℝ :=
  Complex.re (H.diagonal z)

theorem diagonal_smul (lam : Complex) (z : H.V) :
    H.diagonal (H.smul lam z) =
      scalarWeight lam * H.diagonal z := by
  simp [diagonal, scalarWeight, H.h_smul_left, H.h_smul_right]
  ring

theorem diagonalReal_smul' (lam : Complex) (z : H.V) :
    H.diagonalReal (H.smul lam z) =
      scalarWeightReal lam * H.diagonalReal z := by
  simpa [diagonalReal, diagonal] using H.diagonalReal_smul lam z

/-- The two-point Hermitian Gram numerator. -/
def pairNumerator (z w : H.V) : Complex :=
  H.h z w * H.h w z

/-- The two-point Hermitian Gram denominator. -/
def pairDenominator (z w : H.V) : Complex :=
  H.h z z * H.h w w

/-- The two-by-two Hermitian Gram determinant. -/
def gramDet2 (z w : H.V) : Complex :=
  H.pairDenominator z w - H.pairNumerator z w

/-- The raw pair modulus quotient. -/
noncomputable def pairEta (z w : H.V) : Complex :=
  H.pairNumerator z w / H.pairDenominator z w

/-- Hermitian quadrance in Gram-determinant form. -/
noncomputable def quadrance (z w : H.V) : Complex :=
  H.gramDet2 z w / H.pairDenominator z w

/-- Cyclic triple product with the standard Cartan sign convention. -/
def tripleProduct (z₁ z₂ z₃ : H.V) : Complex :=
  - (H.h z₁ z₂ * H.h z₂ z₃ * H.h z₃ z₁)

/-- Hermitian cross-ratio numerator. -/
def crossRatioNumerator (a b c d : H.V) : Complex :=
  H.h c a * H.h d b

/-- Hermitian cross-ratio denominator. -/
def crossRatioDenominator (a b c d : H.V) : Complex :=
  H.h d a * H.h c b

/-- Hermitian cross ratio. -/
noncomputable def crossRatio (a b c d : H.V) : Complex :=
  H.crossRatioNumerator a b c d / H.crossRatioDenominator a b c d

theorem crossRatioNumerator_swap_cd (a b c d : H.V) :
    H.crossRatioNumerator a b d c =
      H.crossRatioDenominator a b c d := by
  rfl

theorem crossRatioDenominator_swap_cd (a b c d : H.V) :
    H.crossRatioDenominator a b d c =
      H.crossRatioNumerator a b c d := by
  rfl

theorem crossRatioNumerator_swap_ab (a b c d : H.V) :
    H.crossRatioNumerator b a c d =
      H.crossRatioDenominator a b c d := by
  simp [crossRatioNumerator, crossRatioDenominator]
  ring

theorem crossRatioDenominator_swap_ab (a b c d : H.V) :
    H.crossRatioDenominator b a c d =
      H.crossRatioNumerator a b c d := by
  simp [crossRatioNumerator, crossRatioDenominator]
  ring

theorem crossRatioNumerator_swap_ab_cd (a b c d : H.V) :
    H.crossRatioNumerator b a d c =
      H.crossRatioNumerator a b c d := by
  simp [crossRatioNumerator]
  ring

theorem crossRatioDenominator_swap_ab_cd (a b c d : H.V) :
    H.crossRatioDenominator b a d c =
      H.crossRatioDenominator a b c d := by
  simp [crossRatioDenominator]
  ring

theorem crossRatioNumerator_pair_swap_eq_star (a b c d : H.V) :
    H.crossRatioNumerator c d a b =
      star (H.crossRatioNumerator a b c d) := by
  unfold crossRatioNumerator
  rw [star_mul]
  rw [← H.hermitian c a, ← H.hermitian d b]
  ring

theorem crossRatioDenominator_pair_swap_eq_star (a b c d : H.V) :
    H.crossRatioDenominator c d a b =
      star (H.crossRatioDenominator a b c d) := by
  unfold crossRatioDenominator
  rw [star_mul]
  rw [← H.hermitian d a, ← H.hermitian c b]

theorem pairNumerator_smul (lam mu : Complex) (z w : H.V) :
    H.pairNumerator (H.smul lam z) (H.smul mu w) =
      scalarWeight lam * scalarWeight mu * H.pairNumerator z w := by
  simp [pairNumerator, scalarWeight, H.h_smul_left, H.h_smul_right]
  ring

theorem pairDenominator_smul (lam mu : Complex) (z w : H.V) :
    H.pairDenominator (H.smul lam z) (H.smul mu w) =
      scalarWeight lam * scalarWeight mu * H.pairDenominator z w := by
  simp [pairDenominator, scalarWeight, H.h_smul_left, H.h_smul_right]
  ring

theorem gramDet2_smul (lam mu : Complex) (z w : H.V) :
    H.gramDet2 (H.smul lam z) (H.smul mu w) =
      scalarWeight lam * scalarWeight mu * H.gramDet2 z w := by
  simp [gramDet2, pairDenominator_smul, pairNumerator_smul]
  ring

theorem pairEta_smul_of_weights_ne_zero
    (lam mu : Complex) (z w : H.V)
    (hlam : scalarWeight lam ≠ 0) (hmu : scalarWeight mu ≠ 0) :
    H.pairEta (H.smul lam z) (H.smul mu w) = H.pairEta z w := by
  rw [pairEta, pairNumerator_smul, pairDenominator_smul]
  exact mul_div_mul_left (H.pairNumerator z w) (H.pairDenominator z w)
    (mul_ne_zero hlam hmu)

theorem quadrance_smul_of_weights_ne_zero
    (lam mu : Complex) (z w : H.V)
    (hlam : scalarWeight lam ≠ 0) (hmu : scalarWeight mu ≠ 0) :
    H.quadrance (H.smul lam z) (H.smul mu w) = H.quadrance z w := by
  rw [quadrance, gramDet2_smul, pairDenominator_smul]
  exact mul_div_mul_left (H.gramDet2 z w) (H.pairDenominator z w)
    (mul_ne_zero hlam hmu)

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

/-- On the non-null pair domain, zero quadrance is exactly vanishing of the
two-point Gram determinant. -/
theorem quadrance_eq_zero_iff_gramDet2_eq_zero {z w : H.V}
    (hden : H.pairDenominator z w ≠ 0) :
    H.quadrance z w = 0 ↔ H.gramDet2 z w = 0 := by
  rw [quadrance, div_eq_zero_iff]
  constructor
  · intro hzero
    rcases hzero with hgram | hden_zero
    · exact hgram
    · exact False.elim (hden hden_zero)
  · intro hgram
    exact Or.inl hgram

theorem tripleProduct_smul (lam₁ lam₂ lam₃ : Complex) (z₁ z₂ z₃ : H.V) :
    H.tripleProduct (H.smul lam₁ z₁) (H.smul lam₂ z₂) (H.smul lam₃ z₃) =
      (scalarWeight lam₁ * scalarWeight lam₂ * scalarWeight lam₃) *
        H.tripleProduct z₁ z₂ z₃ := by
  simp [tripleProduct, scalarWeight, H.h_smul_left, H.h_smul_right]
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

theorem crossRatio_pair_swap_eq_star (a b c d : H.V) :
    H.crossRatio c d a b =
      star (H.crossRatio a b c d) := by
  rw [crossRatio, crossRatio]
  rw [H.crossRatioNumerator_pair_swap_eq_star a b c d,
    H.crossRatioDenominator_pair_swap_eq_star a b c d]
  simp [div_eq_mul_inv, star_mul]
  ring

theorem crossRatio_swap_ab_cd (a b c d : H.V) :
    H.crossRatio b a d c =
      H.crossRatio a b c d := by
  rw [crossRatio, crossRatio]
  rw [H.crossRatioNumerator_swap_ab_cd a b c d,
    H.crossRatioDenominator_swap_ab_cd a b c d]

/-- Minimal algebraic phase equivalence: quotient by nonzero scalar
multiplication.  The later finite-Hermitian layer should refine this to a
norm-scalar quotient. -/
def PhaseEquivalent (x y : Complex) : Prop :=
  ∃ scale : Complex, scale ≠ 0 ∧ y = scale * x

theorem phaseEquivalent_refl (x : Complex) :
    PhaseEquivalent x x := by
  refine ⟨1, one_ne_zero, ?_⟩
  simp

theorem phaseEquivalent_symm {x y : Complex}
    (hxy : PhaseEquivalent x y) :
    PhaseEquivalent y x := by
  rcases hxy with ⟨scale, hscale, hy⟩
  refine ⟨scale⁻¹, inv_ne_zero hscale, ?_⟩
  have hscale_cancel : scale⁻¹ * scale = 1 := inv_mul_cancel₀ hscale
  calc
    x = 1 * x := by simp
    _ = (scale⁻¹ * scale) * x := by rw [hscale_cancel]
    _ = scale⁻¹ * (scale * x) := by ring
    _ = scale⁻¹ * y := by rw [← hy]

theorem phaseEquivalent_trans {x y z : Complex}
    (hxy : PhaseEquivalent x y) (hyz : PhaseEquivalent y z) :
    PhaseEquivalent x z := by
  rcases hxy with ⟨scale₁, hscale₁, hy⟩
  rcases hyz with ⟨scale₂, hscale₂, hz⟩
  refine ⟨scale₂ * scale₁, mul_ne_zero hscale₂ hscale₁, ?_⟩
  rw [hz, hy]
  ring

theorem phaseEquivalent_star {x y : Complex}
    (hxy : PhaseEquivalent x y) :
    PhaseEquivalent (star x) (star y) := by
  rcases hxy with ⟨scale, hscale, hy⟩
  refine ⟨star scale, star_ne_zero_of_ne_zero hscale, ?_⟩
  rw [hy]
  simp [star_mul]
  ring

/-- Setoid of algebraic phase classes. -/
def phaseSetoid : Setoid Complex where
  r := PhaseEquivalent
  iseqv := {
    refl := phaseEquivalent_refl
    symm := by
      intro _ _ h
      exact phaseEquivalent_symm h
    trans := by
      intro _ _ _ h₁ h₂
      exact phaseEquivalent_trans h₁ h₂
  }

/-- Algebraic phase class quotient. -/
def PhaseClass : Type :=
  Quot phaseSetoid

/-- Complex conjugation on algebraic phase classes. -/
noncomputable def phaseClassStar : PhaseClass -> PhaseClass :=
  Quot.lift (fun x : Complex => Quot.mk phaseSetoid (star x))
    (by
      intro x y hxy
      exact Quot.sound (phaseEquivalent_star hxy))

theorem phaseClassStar_involutive (x : PhaseClass) :
    phaseClassStar (phaseClassStar x) = x := by
  refine Quot.inductionOn x ?_
  intro z
  change Quot.mk phaseSetoid (star (star z)) = Quot.mk phaseSetoid z
  simp

/-- Hermitian norm-scalar phase equivalence.  This is the algebraic
replacement for the analytic quotient `C^*/R_{>0}` and is the form that later
generalizes to finite Hermitian fields. -/
def NormPhaseEquivalent (x y : Complex) : Prop :=
  ∃ lam : Complex, scalarWeight lam ≠ 0 ∧ y = scalarWeight lam * x

theorem normPhaseEquivalent_refl (x : Complex) :
    NormPhaseEquivalent x x := by
  refine ⟨1, scalarWeight_one_ne_zero, ?_⟩
  simp [scalarWeight]

theorem normPhaseEquivalent_symm {x y : Complex}
    (hxy : NormPhaseEquivalent x y) :
    NormPhaseEquivalent y x := by
  rcases hxy with ⟨lam, hlam, hy⟩
  refine ⟨lam⁻¹, scalarWeight_inv_ne_zero hlam, ?_⟩
  have hcancel := scalarWeight_inv_mul hlam
  calc
    x = 1 * x := by simp
    _ = (scalarWeight lam⁻¹ * scalarWeight lam) * x := by rw [hcancel]
    _ = scalarWeight lam⁻¹ * (scalarWeight lam * x) := by ring
    _ = scalarWeight lam⁻¹ * y := by rw [← hy]

theorem normPhaseEquivalent_trans {x y z : Complex}
    (hxy : NormPhaseEquivalent x y) (hyz : NormPhaseEquivalent y z) :
    NormPhaseEquivalent x z := by
  rcases hxy with ⟨lam₁, h₁, hy⟩
  rcases hyz with ⟨lam₂, h₂, hz⟩
  refine ⟨lam₂ * lam₁, scalarWeight_mul_ne_zero h₂ h₁, ?_⟩
  rw [hz, hy, scalarWeight_mul]
  ring

theorem normPhaseEquivalent_star {x y : Complex}
    (hxy : NormPhaseEquivalent x y) :
    NormPhaseEquivalent (star x) (star y) := by
  rcases hxy with ⟨lam, hlam, hy⟩
  refine ⟨lam, hlam, ?_⟩
  rw [hy]
  rw [star_mul, star_scalarWeight]
  ring

/-- Setoid of Hermitian norm-scalar phase classes. -/
def normPhaseSetoid : Setoid Complex where
  r := NormPhaseEquivalent
  iseqv := {
    refl := normPhaseEquivalent_refl
    symm := by
      intro _ _ h
      exact normPhaseEquivalent_symm h
    trans := by
      intro _ _ _ h₁ h₂
      exact normPhaseEquivalent_trans h₁ h₂
  }

/-- Hermitian norm-scalar phase class quotient. -/
def NormPhaseClass : Type :=
  Quot normPhaseSetoid

/-- Complex conjugation on Hermitian norm-scalar phase classes. -/
noncomputable def normPhaseClassStar : NormPhaseClass -> NormPhaseClass :=
  Quot.lift (fun x : Complex => Quot.mk normPhaseSetoid (star x))
    (by
      intro x y hxy
      exact Quot.sound (normPhaseEquivalent_star hxy))

theorem normPhaseClassStar_involutive (x : NormPhaseClass) :
    normPhaseClassStar (normPhaseClassStar x) = x := by
  refine Quot.inductionOn x ?_
  intro z
  change Quot.mk normPhaseSetoid (star (star z)) = Quot.mk normPhaseSetoid z
  simp

/-- Projective equivalence of raw representatives: the right representative is
obtained from the left by a nonzero complex scalar weight. -/
def ProjectivelyEquivalent (z w : H.V) : Prop :=
  ∃ lam : Complex, scalarWeight lam ≠ 0 ∧ w = H.smul lam z

theorem projectivelyEquivalent_refl (z : H.V) :
    H.ProjectivelyEquivalent z z := by
  refine ⟨1, scalarWeight_one_ne_zero, ?_⟩
  rw [H.smul_one]

theorem projectivelyEquivalent_symm {z w : H.V}
    (hzw : H.ProjectivelyEquivalent z w) :
    H.ProjectivelyEquivalent w z := by
  rcases hzw with ⟨lam, hlam, hw⟩
  refine ⟨lam⁻¹, scalarWeight_inv_ne_zero hlam, ?_⟩
  have hlam0 : lam ≠ 0 := ne_zero_of_scalarWeight_ne_zero hlam
  have hscale : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam0
  calc
    z = H.smul 1 z := by rw [H.smul_one]
    _ = H.smul (lam⁻¹ * lam) z := by rw [hscale]
    _ = H.smul lam⁻¹ (H.smul lam z) := by rw [H.smul_mul]
    _ = H.smul lam⁻¹ w := by rw [← hw]

theorem projectivelyEquivalent_trans {x y z : H.V}
    (hxy : H.ProjectivelyEquivalent x y)
    (hyz : H.ProjectivelyEquivalent y z) :
    H.ProjectivelyEquivalent x z := by
  rcases hxy with ⟨lam, hlam, hy⟩
  rcases hyz with ⟨mu, hmu, hz⟩
  refine ⟨mu * lam, scalarWeight_mul_ne_zero hmu hlam, ?_⟩
  rw [hz, hy, H.smul_mul]

/-- Projective point setoid on raw representatives. -/
def projectiveSetoid : Setoid H.V where
  r := H.ProjectivelyEquivalent
  iseqv := {
    refl := H.projectivelyEquivalent_refl
    symm := by
      intro _ _ h
      exact H.projectivelyEquivalent_symm h
    trans := by
      intro _ _ _ hxy hyz
      exact H.projectivelyEquivalent_trans hxy hyz
  }

/-- Abstract projective points for the Hermitian carrier. -/
def ProjectivePoint : Type u :=
  Quot H.projectiveSetoid

/-- A non-null pair representative, the quotient-level domain for `eta_H` and
`q_H`. -/
structure NonNullPairRepresentative where
  left : H.V
  right : H.V
  denominator_ne_zero : H.pairDenominator left right ≠ 0

namespace NonNullPairRepresentative

variable {H}

/-- Pair modulus read from a non-null pair representative. -/
noncomputable def eta (P : H.NonNullPairRepresentative) : Complex :=
  H.pairEta P.left P.right

/-- Hermitian quadrance read from a non-null pair representative. -/
noncomputable def quadrance (P : H.NonNullPairRepresentative) : Complex :=
  H.quadrance P.left P.right

/-- Swap the two entries of a non-null pair representative. -/
def swap (P : H.NonNullPairRepresentative) :
    H.NonNullPairRepresentative where
  left := P.right
  right := P.left
  denominator_ne_zero := by
    rw [← H.pairDenominator_comm P.left P.right]
    exact P.denominator_ne_zero

/-- Rescale a pair representative by nonzero projective scalars. -/
def rescale (P : H.NonNullPairRepresentative)
    (lam mu : Complex)
    (hlam : scalarWeight lam ≠ 0) (hmu : scalarWeight mu ≠ 0) :
    H.NonNullPairRepresentative where
  left := H.smul lam P.left
  right := H.smul mu P.right
  denominator_ne_zero := by
    rw [H.pairDenominator_smul]
    exact mul_ne_zero (mul_ne_zero hlam hmu) P.denominator_ne_zero

/-- Equivalence of non-null pair representatives under independent projective
rescaling of each component. -/
def Equivalent (P Q : H.NonNullPairRepresentative) : Prop :=
  H.ProjectivelyEquivalent P.left Q.left ∧
    H.ProjectivelyEquivalent P.right Q.right

theorem equivalent_refl (P : H.NonNullPairRepresentative) :
    Equivalent P P :=
  ⟨H.projectivelyEquivalent_refl P.left,
    H.projectivelyEquivalent_refl P.right⟩

theorem equivalent_symm {P Q : H.NonNullPairRepresentative}
    (hPQ : Equivalent P Q) :
    Equivalent Q P :=
  ⟨H.projectivelyEquivalent_symm hPQ.1,
    H.projectivelyEquivalent_symm hPQ.2⟩

theorem equivalent_trans {P Q R : H.NonNullPairRepresentative}
    (hPQ : Equivalent P Q) (hQR : Equivalent Q R) :
    Equivalent P R :=
  ⟨H.projectivelyEquivalent_trans hPQ.1 hQR.1,
    H.projectivelyEquivalent_trans hPQ.2 hQR.2⟩

/-- Setoid for non-null projective pairs. -/
def setoid : Setoid H.NonNullPairRepresentative where
  r := Equivalent
  iseqv := {
    refl := equivalent_refl
    symm := by
      intro _ _ h
      exact equivalent_symm h
    trans := by
      intro _ _ _ h₁ h₂
      exact equivalent_trans h₁ h₂
  }

theorem eta_eq_of_equivalent {P Q : H.NonNullPairRepresentative}
    (hPQ : Equivalent P Q) :
    P.eta = Q.eta := by
  rcases hPQ.1 with ⟨lam, hlam, hleft⟩
  rcases hPQ.2 with ⟨mu, hmu, hright⟩
  unfold eta
  rw [hleft, hright]
  exact (H.pairEta_smul_of_weights_ne_zero lam mu P.left P.right hlam hmu).symm

theorem quadrance_eq_of_equivalent {P Q : H.NonNullPairRepresentative}
    (hPQ : Equivalent P Q) :
    P.quadrance = Q.quadrance := by
  rcases hPQ.1 with ⟨lam, hlam, hleft⟩
  rcases hPQ.2 with ⟨mu, hmu, hright⟩
  unfold quadrance
  rw [hleft, hright]
  exact (H.quadrance_smul_of_weights_ne_zero lam mu P.left P.right hlam hmu).symm

/-- Swapping a pair representative preserves the pair modulus. -/
theorem eta_swap (P : H.NonNullPairRepresentative) :
    P.swap.eta = P.eta :=
  (H.pairEta_comm P.left P.right).symm

/-- Swapping a pair representative preserves Hermitian quadrance. -/
theorem quadrance_swap (P : H.NonNullPairRepresentative) :
    P.swap.quadrance = P.quadrance :=
  (H.quadrance_comm P.left P.right).symm

theorem quadrance_eq_one_sub_eta (P : H.NonNullPairRepresentative) :
    P.quadrance = 1 - P.eta :=
  H.quadrance_eq_one_sub_pairEta P.denominator_ne_zero

theorem eta_add_quadrance_eq_one (P : H.NonNullPairRepresentative) :
    P.eta + P.quadrance = 1 :=
  H.pairEta_add_quadrance_eq_one P.denominator_ne_zero

/-- Representative-level zero quadrance is exactly two-point Gram
degeneracy. -/
theorem quadrance_eq_zero_iff_gramDet2_eq_zero
    (P : H.NonNullPairRepresentative) :
    P.quadrance = 0 ↔ H.gramDet2 P.left P.right = 0 :=
  H.quadrance_eq_zero_iff_gramDet2_eq_zero
    P.denominator_ne_zero

theorem rescale_equivalent (P : H.NonNullPairRepresentative)
    (lam mu : Complex)
    (hlam : scalarWeight lam ≠ 0) (hmu : scalarWeight mu ≠ 0) :
    Equivalent P (P.rescale lam mu hlam hmu) :=
  ⟨⟨lam, hlam, rfl⟩, ⟨mu, hmu, rfl⟩⟩

/-- Swapping respects equivalence of pair representatives. -/
theorem swap_equivalent_of_equivalent {P Q : H.NonNullPairRepresentative}
    (hPQ : Equivalent P Q) :
    Equivalent P.swap Q.swap :=
  ⟨hPQ.2, hPQ.1⟩

/-- Swapping a pair twice returns to an equivalent representative. -/
theorem swap_swap_equivalent (P : H.NonNullPairRepresentative) :
    Equivalent P.swap.swap P :=
  ⟨H.projectivelyEquivalent_refl P.left,
    H.projectivelyEquivalent_refl P.right⟩

/-- Vanishing of the two-point Gram determinant is invariant under
representative equivalence. -/
theorem gramDet2_eq_zero_iff_of_equivalent
    {P Q : H.NonNullPairRepresentative}
    (hPQ : Equivalent P Q) :
    H.gramDet2 P.left P.right = 0 ↔
      H.gramDet2 Q.left Q.right = 0 := by
  rcases hPQ.1 with ⟨lam, hlam, hleft⟩
  rcases hPQ.2 with ⟨mu, hmu, hright⟩
  rw [hleft, hright, H.gramDet2_smul]
  constructor
  · intro hgram
    rw [hgram, mul_zero]
  · intro hscaled
    have hscale : scalarWeight lam * scalarWeight mu ≠ 0 :=
      mul_ne_zero hlam hmu
    rcases mul_eq_zero.mp hscaled with hscale_zero | hgram
    · exact False.elim (hscale hscale_zero)
    · exact hgram

/-- Swapping a pair preserves two-point Gram degeneracy. -/
theorem gramDet2_eq_zero_swap
    (P : H.NonNullPairRepresentative) :
    H.gramDet2 P.swap.left P.swap.right = 0 ↔
      H.gramDet2 P.left P.right = 0 := by
  change H.gramDet2 P.right P.left = 0 ↔
    H.gramDet2 P.left P.right = 0
  rw [← H.gramDet2_comm P.left P.right]

end NonNullPairRepresentative

/-- Quotient type of non-null projective pairs. -/
def NonNullPairPoint : Type u :=
  Quot (NonNullPairRepresentative.setoid (H := H))

/-- Quotient-level pair modulus. -/
noncomputable def projectivePairEta : H.NonNullPairPoint -> Complex :=
  Quot.lift (fun P : H.NonNullPairRepresentative => P.eta)
    (by
      intro P Q hPQ
      exact NonNullPairRepresentative.eta_eq_of_equivalent hPQ)

/-- Quotient-level Hermitian quadrance. -/
noncomputable def projectiveQuadrance : H.NonNullPairPoint -> Complex :=
  Quot.lift (fun P : H.NonNullPairRepresentative => P.quadrance)
    (by
      intro P Q hPQ
      exact NonNullPairRepresentative.quadrance_eq_of_equivalent hPQ)

/-- Quotient-level two-point Gram degeneracy predicate. -/
def projectivePairGramDegenerate :
    H.NonNullPairPoint -> Prop :=
  Quot.lift
    (fun P : H.NonNullPairRepresentative =>
      H.gramDet2 P.left P.right = 0)
    (by
      intro P Q hPQ
      exact propext
        (NonNullPairRepresentative.gramDet2_eq_zero_iff_of_equivalent hPQ))

/-- Swap the two entries of a non-null projective pair. -/
noncomputable def projectivePairSwap :
    H.NonNullPairPoint -> H.NonNullPairPoint :=
  Quot.lift
    (fun P : H.NonNullPairRepresentative =>
      Quot.mk (NonNullPairRepresentative.setoid (H := H)) P.swap)
    (by
      intro P Q hPQ
      exact Quot.sound
        (NonNullPairRepresentative.swap_equivalent_of_equivalent hPQ))

/-- Quotient-level pair modulus is invariant under swapping the pair. -/
theorem projectivePairEta_swap (P : H.NonNullPairPoint) :
    H.projectivePairEta (H.projectivePairSwap P) =
      H.projectivePairEta P := by
  refine Quot.inductionOn P ?_
  intro R
  exact R.eta_swap

/-- Quotient-level Hermitian quadrance is invariant under swapping the pair. -/
theorem projectiveQuadrance_swap (P : H.NonNullPairPoint) :
    H.projectiveQuadrance (H.projectivePairSwap P) =
      H.projectiveQuadrance P := by
  refine Quot.inductionOn P ?_
  intro R
  exact R.quadrance_swap

/-- The quotient-level pair swap is an involution. -/
theorem projectivePairSwap_involutive (P : H.NonNullPairPoint) :
    H.projectivePairSwap (H.projectivePairSwap P) = P := by
  refine Quot.inductionOn P ?_
  intro R
  exact Quot.sound R.swap_swap_equivalent

/-- Quotient-level complement law `q_H = 1 - eta_H`. -/
theorem projectiveQuadrance_eq_one_sub_projectivePairEta
    (P : H.NonNullPairPoint) :
    H.projectiveQuadrance P = 1 - H.projectivePairEta P := by
  refine Quot.inductionOn P ?_
  intro R
  exact R.quadrance_eq_one_sub_eta

/-- Quotient-level form of `eta_H + q_H = 1`. -/
theorem projectivePairEta_add_projectiveQuadrance_eq_one
    (P : H.NonNullPairPoint) :
    H.projectivePairEta P + H.projectiveQuadrance P = 1 := by
  refine Quot.inductionOn P ?_
  intro R
  exact R.eta_add_quadrance_eq_one

/-- Quotient-level zero quadrance is exactly quotient-level two-point Gram
degeneracy. -/
theorem projectiveQuadrance_eq_zero_iff_pairGramDegenerate
    (P : H.NonNullPairPoint) :
    H.projectiveQuadrance P = 0 ↔
      H.projectivePairGramDegenerate P := by
  refine Quot.inductionOn P ?_
  intro R
  exact R.quadrance_eq_zero_iff_gramDet2_eq_zero

/-- Quotient-level two-point Gram degeneracy is invariant under swapping the
pair. -/
theorem projectivePairGramDegenerate_swap
    (P : H.NonNullPairPoint) :
    H.projectivePairGramDegenerate (H.projectivePairSwap P) ↔
      H.projectivePairGramDegenerate P := by
  refine Quot.inductionOn P ?_
  intro R
  exact R.gramDet2_eq_zero_swap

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

/-- Algebraic phase class read from a representative triple. -/
def phaseClass (T : H.TripleRepresentative) : PhaseClass :=
  Quot.mk phaseSetoid T.value

/-- Norm-scalar phase class read from a representative triple. -/
def normPhaseClass (T : H.TripleRepresentative) : NormPhaseClass :=
  Quot.mk normPhaseSetoid T.value

/-- Cyclically permute a representative triple. -/
def cycle (T : H.TripleRepresentative) :
    H.TripleRepresentative where
  z₁ := T.z₂
  z₂ := T.z₃
  z₃ := T.z₁

/-- Reverse the cyclic orientation of a representative triple. -/
def reverse (T : H.TripleRepresentative) :
    H.TripleRepresentative where
  z₁ := T.z₃
  z₂ := T.z₂
  z₃ := T.z₁

/-- Equivalence of triples under independent projective rescaling. -/
def Equivalent (T U : H.TripleRepresentative) : Prop :=
  H.ProjectivelyEquivalent T.z₁ U.z₁ ∧
    H.ProjectivelyEquivalent T.z₂ U.z₂ ∧
      H.ProjectivelyEquivalent T.z₃ U.z₃

theorem equivalent_refl (T : H.TripleRepresentative) :
    Equivalent T T :=
  ⟨H.projectivelyEquivalent_refl T.z₁,
    H.projectivelyEquivalent_refl T.z₂,
    H.projectivelyEquivalent_refl T.z₃⟩

theorem equivalent_symm {T U : H.TripleRepresentative}
    (hTU : Equivalent T U) :
    Equivalent U T :=
  ⟨H.projectivelyEquivalent_symm hTU.1,
    H.projectivelyEquivalent_symm hTU.2.1,
    H.projectivelyEquivalent_symm hTU.2.2⟩

theorem equivalent_trans {T U W : H.TripleRepresentative}
    (hTU : Equivalent T U) (hUW : Equivalent U W) :
    Equivalent T W :=
  ⟨H.projectivelyEquivalent_trans hTU.1 hUW.1,
    H.projectivelyEquivalent_trans hTU.2.1 hUW.2.1,
    H.projectivelyEquivalent_trans hTU.2.2 hUW.2.2⟩

/-- Setoid for projective triples. -/
def setoid : Setoid H.TripleRepresentative where
  r := Equivalent
  iseqv := {
    refl := equivalent_refl
    symm := by
      intro _ _ h
      exact equivalent_symm h
    trans := by
      intro _ _ _ h₁ h₂
      exact equivalent_trans h₁ h₂
  }

theorem phaseEquivalent_value_of_equivalent {T U : H.TripleRepresentative}
    (hTU : Equivalent T U) :
    PhaseEquivalent T.value U.value := by
  rcases hTU.1 with ⟨lam₁, h₁, hz₁⟩
  rcases hTU.2.1 with ⟨lam₂, h₂, hz₂⟩
  rcases hTU.2.2 with ⟨lam₃, h₃, hz₃⟩
  refine ⟨scalarWeight lam₁ * scalarWeight lam₂ * scalarWeight lam₃,
    mul_ne_zero (mul_ne_zero h₁ h₂) h₃, ?_⟩
  unfold value
  rw [hz₁, hz₂, hz₃]
  exact H.tripleProduct_smul lam₁ lam₂ lam₃ T.z₁ T.z₂ T.z₃

theorem normPhaseEquivalent_value_of_equivalent
    {T U : H.TripleRepresentative} (hTU : Equivalent T U) :
    NormPhaseEquivalent T.value U.value := by
  rcases hTU.1 with ⟨lam₁, h₁, hz₁⟩
  rcases hTU.2.1 with ⟨lam₂, h₂, hz₂⟩
  rcases hTU.2.2 with ⟨lam₃, h₃, hz₃⟩
  refine ⟨(lam₁ * lam₂) * lam₃,
    scalarWeight_mul_ne_zero (scalarWeight_mul_ne_zero h₁ h₂) h₃, ?_⟩
  have hscale :
      scalarWeight ((lam₁ * lam₂) * lam₃) =
        scalarWeight lam₁ * scalarWeight lam₂ * scalarWeight lam₃ := by
    rw [scalarWeight_mul, scalarWeight_mul]
  unfold value
  rw [hz₁, hz₂, hz₃, hscale]
  exact H.tripleProduct_smul lam₁ lam₂ lam₃ T.z₁ T.z₂ T.z₃

theorem phaseClass_eq_of_equivalent {T U : H.TripleRepresentative}
    (hTU : Equivalent T U) :
    T.phaseClass = U.phaseClass :=
  Quot.sound (phaseEquivalent_value_of_equivalent hTU)

theorem normPhaseClass_eq_of_equivalent {T U : H.TripleRepresentative}
    (hTU : Equivalent T U) :
    T.normPhaseClass = U.normPhaseClass :=
  Quot.sound (normPhaseEquivalent_value_of_equivalent hTU)

/-- Cyclic permutation preserves the representative triple-product value. -/
theorem value_cycle (T : H.TripleRepresentative) :
    T.cycle.value = T.value :=
  H.tripleProduct_cyclic T.z₁ T.z₂ T.z₃

/-- Three cyclic permutations return to the original representative triple. -/
theorem cycle_order_three (T : H.TripleRepresentative) :
    T.cycle.cycle.cycle = T := by
  cases T
  rfl

/-- Cyclic permutation preserves the algebraic phase class. -/
theorem phaseClass_cycle (T : H.TripleRepresentative) :
    T.cycle.phaseClass = T.phaseClass := by
  change Quot.mk phaseSetoid T.cycle.value =
    Quot.mk phaseSetoid T.value
  rw [T.value_cycle]

/-- Cyclic permutation preserves the norm-scalar phase class. -/
theorem normPhaseClass_cycle (T : H.TripleRepresentative) :
    T.cycle.normPhaseClass = T.normPhaseClass := by
  change Quot.mk normPhaseSetoid T.cycle.value =
    Quot.mk normPhaseSetoid T.value
  rw [T.value_cycle]

/-- Reversing cyclic orientation conjugates the representative triple-product
value. -/
theorem value_reverse_eq_star (T : H.TripleRepresentative) :
    T.reverse.value = star T.value :=
  H.tripleProduct_reverse_eq_star T.z₁ T.z₂ T.z₃

/-- Reversing cyclic orientation twice returns to the original representative
triple. -/
theorem reverse_reverse (T : H.TripleRepresentative) :
    T.reverse.reverse = T := by
  cases T
  rfl

/-- Reversal after a cyclic permutation is the same as two cyclic permutations
after reversal. -/
theorem reverse_cycle_eq_cycle_cycle_reverse (T : H.TripleRepresentative) :
    T.cycle.reverse = T.reverse.cycle.cycle := by
  cases T
  rfl

/-- Two cyclic permutations after reversal are the same as reversal after one
cyclic permutation. -/
theorem cycle_cycle_reverse_eq_reverse_cycle (T : H.TripleRepresentative) :
    T.reverse.cycle.cycle = T.cycle.reverse :=
  (T.reverse_cycle_eq_cycle_cycle_reverse).symm

/-- Cycling after reversal after cycling returns the reversal. -/
theorem cycle_reverse_cycle_eq_reverse (T : H.TripleRepresentative) :
    T.cycle.reverse.cycle = T.reverse := by
  cases T
  rfl

/-- Reversal after cycling after reversal is two cyclic permutations. -/
theorem reverse_cycle_reverse_eq_cycle_cycle
    (T : H.TripleRepresentative) :
    T.reverse.cycle.reverse = T.cycle.cycle := by
  cases T
  rfl

/-- Reversing cyclic orientation applies conjugation to the algebraic phase
class. -/
theorem phaseClass_reverse (T : H.TripleRepresentative) :
    T.reverse.phaseClass = phaseClassStar T.phaseClass := by
  change Quot.mk phaseSetoid T.reverse.value =
    phaseClassStar (Quot.mk phaseSetoid T.value)
  rw [T.value_reverse_eq_star]
  rfl

/-- Reversing cyclic orientation applies conjugation to the norm-scalar phase
class. -/
theorem normPhaseClass_reverse (T : H.TripleRepresentative) :
    T.reverse.normPhaseClass = normPhaseClassStar T.normPhaseClass := by
  change Quot.mk normPhaseSetoid T.reverse.value =
    normPhaseClassStar (Quot.mk normPhaseSetoid T.value)
  rw [T.value_reverse_eq_star]
  rfl

/-- Cyclic permutation respects equivalence of triple representatives. -/
theorem cycle_equivalent_of_equivalent {T U : H.TripleRepresentative}
    (hTU : Equivalent T U) :
    Equivalent T.cycle U.cycle :=
  ⟨hTU.2.1, hTU.2.2, hTU.1⟩

/-- Orientation reversal respects equivalence of triple representatives. -/
theorem reverse_equivalent_of_equivalent {T U : H.TripleRepresentative}
    (hTU : Equivalent T U) :
    Equivalent T.reverse U.reverse :=
  ⟨hTU.2.2, hTU.2.1, hTU.1⟩

end TripleRepresentative

/-- Quotient type of projective triples. -/
def TriplePoint : Type u :=
  Quot (TripleRepresentative.setoid (H := H))

/-- Quotient-level triple-product phase class. -/
noncomputable def projectiveTriplePhase : H.TriplePoint -> PhaseClass :=
  Quot.lift (fun T : H.TripleRepresentative => T.phaseClass)
    (by
      intro T U hTU
      exact TripleRepresentative.phaseClass_eq_of_equivalent hTU)

/-- Quotient-level triple-product phase class modulo Hermitian norm scalars. -/
noncomputable def projectiveTripleNormPhase :
    H.TriplePoint -> NormPhaseClass :=
  Quot.lift (fun T : H.TripleRepresentative => T.normPhaseClass)
    (by
      intro T U hTU
      exact TripleRepresentative.normPhaseClass_eq_of_equivalent hTU)

/-- Cyclically permute a projective triple. -/
noncomputable def projectiveTripleCycle :
    H.TriplePoint -> H.TriplePoint :=
  Quot.lift
    (fun T : H.TripleRepresentative =>
      Quot.mk (TripleRepresentative.setoid (H := H)) T.cycle)
    (by
      intro T U hTU
      exact Quot.sound
        (TripleRepresentative.cycle_equivalent_of_equivalent hTU))

/-- The quotient-level algebraic phase class is invariant under cyclic
permutation. -/
theorem projectiveTriplePhase_cycle (T : H.TriplePoint) :
    H.projectiveTriplePhase (H.projectiveTripleCycle T) =
      H.projectiveTriplePhase T := by
  refine Quot.inductionOn T ?_
  intro R
  exact R.phaseClass_cycle

/-- The quotient-level norm-scalar phase class is invariant under cyclic
permutation. -/
theorem projectiveTripleNormPhase_cycle (T : H.TriplePoint) :
    H.projectiveTripleNormPhase (H.projectiveTripleCycle T) =
      H.projectiveTripleNormPhase T := by
  refine Quot.inductionOn T ?_
  intro R
  exact R.normPhaseClass_cycle

/-- The quotient-level cyclic permutation has order three. -/
theorem projectiveTripleCycle_order_three (T : H.TriplePoint) :
    H.projectiveTripleCycle
      (H.projectiveTripleCycle (H.projectiveTripleCycle T)) = T := by
  refine Quot.inductionOn T ?_
  intro R
  change Quot.mk (TripleRepresentative.setoid (H := H))
      R.cycle.cycle.cycle =
    Quot.mk (TripleRepresentative.setoid (H := H)) R
  rw [R.cycle_order_three]

/-- Reverse cyclic orientation of a projective triple. -/
noncomputable def projectiveTripleReverse :
    H.TriplePoint -> H.TriplePoint :=
  Quot.lift
    (fun T : H.TripleRepresentative =>
      Quot.mk (TripleRepresentative.setoid (H := H)) T.reverse)
    (by
      intro T U hTU
      exact Quot.sound
        (TripleRepresentative.reverse_equivalent_of_equivalent hTU))

/-- Reversing cyclic orientation conjugates the quotient-level algebraic
triple phase. -/
theorem projectiveTriplePhase_reverse (T : H.TriplePoint) :
    H.projectiveTriplePhase (H.projectiveTripleReverse T) =
      phaseClassStar (H.projectiveTriplePhase T) := by
  refine Quot.inductionOn T ?_
  intro R
  exact R.phaseClass_reverse

/-- Reversing cyclic orientation conjugates the quotient-level norm-scalar
triple phase. -/
theorem projectiveTripleNormPhase_reverse (T : H.TriplePoint) :
    H.projectiveTripleNormPhase (H.projectiveTripleReverse T) =
      normPhaseClassStar (H.projectiveTripleNormPhase T) := by
  refine Quot.inductionOn T ?_
  intro R
  exact R.normPhaseClass_reverse

/-- The quotient-level orientation reversal is an involution. -/
theorem projectiveTripleReverse_involutive (T : H.TriplePoint) :
    H.projectiveTripleReverse (H.projectiveTripleReverse T) = T := by
  refine Quot.inductionOn T ?_
  intro R
  change Quot.mk (TripleRepresentative.setoid (H := H))
      R.reverse.reverse =
    Quot.mk (TripleRepresentative.setoid (H := H)) R
  rw [R.reverse_reverse]

/-- Quotient-level dihedral relation: reversal after a cycle is two cycles
after reversal. -/
theorem projectiveTripleReverse_cycle_eq_cycle_cycle_reverse
    (T : H.TriplePoint) :
    H.projectiveTripleReverse (H.projectiveTripleCycle T) =
      H.projectiveTripleCycle
        (H.projectiveTripleCycle (H.projectiveTripleReverse T)) := by
  refine Quot.inductionOn T ?_
  intro R
  change Quot.mk (TripleRepresentative.setoid (H := H))
      R.cycle.reverse =
    Quot.mk (TripleRepresentative.setoid (H := H))
      R.reverse.cycle.cycle
  rw [R.reverse_cycle_eq_cycle_cycle_reverse]

/-- Quotient-level companion dihedral relation: cycling after reversal after
cycling returns reversal. -/
theorem projectiveTripleCycle_reverse_cycle_eq_reverse
    (T : H.TriplePoint) :
    H.projectiveTripleCycle
      (H.projectiveTripleReverse (H.projectiveTripleCycle T)) =
        H.projectiveTripleReverse T := by
  refine Quot.inductionOn T ?_
  intro R
  change Quot.mk (TripleRepresentative.setoid (H := H))
      R.cycle.reverse.cycle =
    Quot.mk (TripleRepresentative.setoid (H := H)) R.reverse
  rw [R.cycle_reverse_cycle_eq_reverse]

/-- Quotient-level companion dihedral relation: reversal after cycling after
reversal is two cycles. -/
theorem projectiveTripleReverse_cycle_reverse_eq_cycle_cycle
    (T : H.TriplePoint) :
    H.projectiveTripleReverse
      (H.projectiveTripleCycle (H.projectiveTripleReverse T)) =
        H.projectiveTripleCycle (H.projectiveTripleCycle T) := by
  refine Quot.inductionOn T ?_
  intro R
  change Quot.mk (TripleRepresentative.setoid (H := H))
      R.reverse.cycle.reverse =
    Quot.mk (TripleRepresentative.setoid (H := H)) R.cycle.cycle
  rw [R.reverse_cycle_reverse_eq_cycle_cycle]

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

/-- Swap the last two slots of a cross-ratio representative on the nonzero
numerator subdomain. -/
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

/-- Swap the first two slots of a cross-ratio representative on the nonzero
numerator subdomain. -/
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
    exact star_ne_zero_of_ne_zero X.denominator_ne_zero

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

/-- Equivalence of cross-ratio representatives under independent projective
rescaling. -/
def Equivalent (X Y : H.CrossRatioRepresentative) : Prop :=
  H.ProjectivelyEquivalent X.a Y.a ∧
    H.ProjectivelyEquivalent X.b Y.b ∧
      H.ProjectivelyEquivalent X.c Y.c ∧
        H.ProjectivelyEquivalent X.d Y.d

theorem equivalent_refl (X : H.CrossRatioRepresentative) :
    Equivalent X X :=
  ⟨H.projectivelyEquivalent_refl X.a,
    H.projectivelyEquivalent_refl X.b,
    H.projectivelyEquivalent_refl X.c,
    H.projectivelyEquivalent_refl X.d⟩

theorem equivalent_symm {X Y : H.CrossRatioRepresentative}
    (hXY : Equivalent X Y) :
    Equivalent Y X :=
  ⟨H.projectivelyEquivalent_symm hXY.1,
    H.projectivelyEquivalent_symm hXY.2.1,
    H.projectivelyEquivalent_symm hXY.2.2.1,
    H.projectivelyEquivalent_symm hXY.2.2.2⟩

theorem equivalent_trans {X Y Z : H.CrossRatioRepresentative}
    (hXY : Equivalent X Y) (hYZ : Equivalent Y Z) :
    Equivalent X Z :=
  ⟨H.projectivelyEquivalent_trans hXY.1 hYZ.1,
    H.projectivelyEquivalent_trans hXY.2.1 hYZ.2.1,
    H.projectivelyEquivalent_trans hXY.2.2.1 hYZ.2.2.1,
    H.projectivelyEquivalent_trans hXY.2.2.2 hYZ.2.2.2⟩

/-- Setoid for projective cross-ratio quadruples. -/
def setoid : Setoid H.CrossRatioRepresentative where
  r := Equivalent
  iseqv := {
    refl := equivalent_refl
    symm := by
      intro _ _ h
      exact equivalent_symm h
    trans := by
      intro _ _ _ h₁ h₂
      exact equivalent_trans h₁ h₂
  }

theorem value_eq_of_equivalent {X Y : H.CrossRatioRepresentative}
    (hXY : Equivalent X Y) :
    X.value = Y.value := by
  rcases hXY.1 with ⟨lam_a, ha, hza⟩
  rcases hXY.2.1 with ⟨lam_b, hb, hzb⟩
  rcases hXY.2.2.1 with ⟨lam_c, hc, hzc⟩
  rcases hXY.2.2.2 with ⟨lam_d, hd, hzd⟩
  have ha0 : lam_a ≠ 0 := ne_zero_of_scalarWeight_ne_zero ha
  have hb0 : lam_b ≠ 0 := ne_zero_of_scalarWeight_ne_zero hb
  have hc0 : lam_c ≠ 0 := ne_zero_of_scalarWeight_ne_zero hc
  have hd0 : lam_d ≠ 0 := ne_zero_of_scalarWeight_ne_zero hd
  have hscale :
      ((lam_c * star lam_a) * (lam_d * star lam_b)) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero hc0 (star_ne_zero_of_ne_zero ha0))
      (mul_ne_zero hd0 (star_ne_zero_of_ne_zero hb0))
  unfold value
  rw [hza, hzb, hzc, hzd]
  exact (H.crossRatio_smul_of_scale_ne_zero
    lam_a lam_b lam_c lam_d X.a X.b X.c X.d hscale).symm

theorem value_mul_swapCD_eq_one
    (X : H.CrossRatioRepresentative)
    (hnum : H.crossRatioNumerator X.a X.b X.c X.d ≠ 0) :
    X.value * (X.swapCD hnum).value = 1 :=
  H.crossRatio_mul_swap_cd_eq_one hnum X.denominator_ne_zero

theorem value_mul_swapAB_eq_one
    (X : H.CrossRatioRepresentative)
    (hnum : H.crossRatioNumerator X.a X.b X.c X.d ≠ 0) :
    X.value * (X.swapAB hnum).value = 1 :=
  H.crossRatio_mul_swap_ab_eq_one hnum X.denominator_ne_zero

theorem pairSwap_equivalent_of_equivalent {X Y : H.CrossRatioRepresentative}
    (hXY : Equivalent X Y) :
    Equivalent X.pairSwap Y.pairSwap :=
  ⟨hXY.2.2.1, hXY.2.2.2, hXY.1, hXY.2.1⟩

theorem doubleSwap_equivalent_of_equivalent
    {X Y : H.CrossRatioRepresentative}
    (hXY : Equivalent X Y) :
    Equivalent X.doubleSwap Y.doubleSwap :=
  ⟨hXY.2.1, hXY.1, hXY.2.2.2, hXY.2.2.1⟩

theorem pairSwap_pairSwap_equivalent (X : H.CrossRatioRepresentative) :
    Equivalent X.pairSwap.pairSwap X :=
  ⟨H.projectivelyEquivalent_refl X.a,
    H.projectivelyEquivalent_refl X.b,
    H.projectivelyEquivalent_refl X.c,
    H.projectivelyEquivalent_refl X.d⟩

theorem doubleSwap_doubleSwap_equivalent (X : H.CrossRatioRepresentative) :
    Equivalent X.doubleSwap.doubleSwap X :=
  ⟨H.projectivelyEquivalent_refl X.a,
    H.projectivelyEquivalent_refl X.b,
    H.projectivelyEquivalent_refl X.c,
    H.projectivelyEquivalent_refl X.d⟩

/-- Ordered-pair exchange and simultaneous endpoint-pair swap commute on
cross-ratio representatives, up to projective equivalence. -/
theorem pairSwap_doubleSwap_equivalent (X : H.CrossRatioRepresentative) :
    Equivalent X.pairSwap.doubleSwap X.doubleSwap.pairSwap :=
  ⟨H.projectivelyEquivalent_refl X.d,
    H.projectivelyEquivalent_refl X.c,
    H.projectivelyEquivalent_refl X.b,
    H.projectivelyEquivalent_refl X.a⟩

theorem value_pairSwap_eq_star (X : H.CrossRatioRepresentative) :
    X.pairSwap.value = star X.value :=
  H.crossRatio_pair_swap_eq_star X.a X.b X.c X.d

theorem value_doubleSwap_eq (X : H.CrossRatioRepresentative) :
    X.doubleSwap.value = X.value :=
  H.crossRatio_swap_ab_cd X.a X.b X.c X.d

end CrossRatioRepresentative

/-- A representative quadruple for the cross-ratio domain where both the
cross-ratio and its last-slot swap are defined. -/
structure NonzeroCrossRatioRepresentative where
  a : H.V
  b : H.V
  c : H.V
  d : H.V
  numerator_ne_zero : H.crossRatioNumerator a b c d ≠ 0
  denominator_ne_zero : H.crossRatioDenominator a b c d ≠ 0

namespace NonzeroCrossRatioRepresentative

variable {H}

/-- Forget the numerator-nonzero proof and keep the denominator-nonzero
cross-ratio representative. -/
def toCrossRatioRepresentative
    (X : H.NonzeroCrossRatioRepresentative) :
    H.CrossRatioRepresentative where
  a := X.a
  b := X.b
  c := X.c
  d := X.d
  denominator_ne_zero := X.denominator_ne_zero

/-- Cross ratio read from a nonzero representative quadruple. -/
noncomputable def value
    (X : H.NonzeroCrossRatioRepresentative) : Complex :=
  H.crossRatio X.a X.b X.c X.d

/-- Swap the last two slots.  On this refined domain the operation is total. -/
def swapCD (X : H.NonzeroCrossRatioRepresentative) :
    H.NonzeroCrossRatioRepresentative where
  a := X.a
  b := X.b
  c := X.d
  d := X.c
  numerator_ne_zero := by
    rw [H.crossRatioNumerator_swap_cd X.a X.b X.c X.d]
    exact X.denominator_ne_zero
  denominator_ne_zero := by
    rw [H.crossRatioDenominator_swap_cd X.a X.b X.c X.d]
    exact X.numerator_ne_zero

/-- Swap the first two slots.  On this refined domain the operation is total. -/
def swapAB (X : H.NonzeroCrossRatioRepresentative) :
    H.NonzeroCrossRatioRepresentative where
  a := X.b
  b := X.a
  c := X.c
  d := X.d
  numerator_ne_zero := by
    rw [H.crossRatioNumerator_swap_ab X.a X.b X.c X.d]
    exact X.denominator_ne_zero
  denominator_ne_zero := by
    rw [H.crossRatioDenominator_swap_ab X.a X.b X.c X.d]
    exact X.numerator_ne_zero

/-- Equivalence of nonzero cross-ratio representatives under independent
projective rescaling. -/
def Equivalent
    (X Y : H.NonzeroCrossRatioRepresentative) : Prop :=
  CrossRatioRepresentative.Equivalent
    X.toCrossRatioRepresentative Y.toCrossRatioRepresentative

theorem equivalent_refl
    (X : H.NonzeroCrossRatioRepresentative) :
    Equivalent X X :=
  CrossRatioRepresentative.equivalent_refl X.toCrossRatioRepresentative

theorem equivalent_symm
    {X Y : H.NonzeroCrossRatioRepresentative}
    (hXY : Equivalent X Y) :
    Equivalent Y X :=
  CrossRatioRepresentative.equivalent_symm hXY

theorem equivalent_trans
    {X Y Z : H.NonzeroCrossRatioRepresentative}
    (hXY : Equivalent X Y) (hYZ : Equivalent Y Z) :
    Equivalent X Z :=
  CrossRatioRepresentative.equivalent_trans hXY hYZ

/-- Setoid for nonzero projective cross-ratio quadruples. -/
def setoid : Setoid H.NonzeroCrossRatioRepresentative where
  r := Equivalent
  iseqv := {
    refl := equivalent_refl
    symm := by
      intro _ _ h
      exact equivalent_symm h
    trans := by
      intro _ _ _ h₁ h₂
      exact equivalent_trans h₁ h₂
  }

theorem value_eq_of_equivalent
    {X Y : H.NonzeroCrossRatioRepresentative}
    (hXY : Equivalent X Y) :
    X.value = Y.value := by
  change X.toCrossRatioRepresentative.value =
    Y.toCrossRatioRepresentative.value
  exact CrossRatioRepresentative.value_eq_of_equivalent hXY

/-- The nonzero-domain last-slot swap descends through representative
equivalence. -/
theorem swapCD_equivalent_of_equivalent
    {X Y : H.NonzeroCrossRatioRepresentative}
    (hXY : Equivalent X Y) :
    Equivalent X.swapCD Y.swapCD := by
  change CrossRatioRepresentative.Equivalent
    X.swapCD.toCrossRatioRepresentative
    Y.swapCD.toCrossRatioRepresentative
  exact ⟨hXY.1, hXY.2.1, hXY.2.2.2, hXY.2.2.1⟩

/-- The first-two-slot swap descends through representative equivalence. -/
theorem swapAB_equivalent_of_equivalent
    {X Y : H.NonzeroCrossRatioRepresentative}
    (hXY : Equivalent X Y) :
    Equivalent X.swapAB Y.swapAB := by
  change CrossRatioRepresentative.Equivalent
    X.swapAB.toCrossRatioRepresentative
    Y.swapAB.toCrossRatioRepresentative
  exact ⟨hXY.2.1, hXY.1, hXY.2.2.1, hXY.2.2.2⟩

theorem swapCD_swapCD_equivalent
    (X : H.NonzeroCrossRatioRepresentative) :
    Equivalent X.swapCD.swapCD X := by
  change CrossRatioRepresentative.Equivalent
    X.swapCD.swapCD.toCrossRatioRepresentative
    X.toCrossRatioRepresentative
  exact ⟨H.projectivelyEquivalent_refl X.a,
    H.projectivelyEquivalent_refl X.b,
    H.projectivelyEquivalent_refl X.c,
    H.projectivelyEquivalent_refl X.d⟩

theorem swapAB_swapAB_equivalent
    (X : H.NonzeroCrossRatioRepresentative) :
    Equivalent X.swapAB.swapAB X := by
  change CrossRatioRepresentative.Equivalent
    X.swapAB.swapAB.toCrossRatioRepresentative
    X.toCrossRatioRepresentative
  exact ⟨H.projectivelyEquivalent_refl X.a,
    H.projectivelyEquivalent_refl X.b,
    H.projectivelyEquivalent_refl X.c,
    H.projectivelyEquivalent_refl X.d⟩

/-- The first-pair and last-pair endpoint swaps commute on the refined nonzero
cross-ratio domain, up to projective equivalence. -/
theorem swapAB_swapCD_equivalent
    (X : H.NonzeroCrossRatioRepresentative) :
    Equivalent X.swapAB.swapCD X.swapCD.swapAB := by
  change CrossRatioRepresentative.Equivalent
    X.swapAB.swapCD.toCrossRatioRepresentative
    X.swapCD.swapAB.toCrossRatioRepresentative
  exact ⟨H.projectivelyEquivalent_refl X.b,
    H.projectivelyEquivalent_refl X.a,
    H.projectivelyEquivalent_refl X.d,
    H.projectivelyEquivalent_refl X.c⟩

theorem value_mul_swapCD_eq_one
    (X : H.NonzeroCrossRatioRepresentative) :
    X.value * X.swapCD.value = 1 :=
  H.crossRatio_mul_swap_cd_eq_one
    X.numerator_ne_zero X.denominator_ne_zero

theorem value_mul_swapAB_eq_one
    (X : H.NonzeroCrossRatioRepresentative) :
    X.value * X.swapAB.value = 1 :=
  H.crossRatio_mul_swap_ab_eq_one
    X.numerator_ne_zero X.denominator_ne_zero

/-- Combining the first-pair and last-pair endpoint swaps preserves the
cross-ratio value on the refined nonzero domain. -/
theorem value_swapAB_swapCD_eq
    (X : H.NonzeroCrossRatioRepresentative) :
    X.swapAB.swapCD.value = X.value :=
  H.crossRatio_swap_ab_cd X.a X.b X.c X.d

end NonzeroCrossRatioRepresentative

/-- Quotient type of projective cross-ratio quadruples. -/
def CrossRatioPoint : Type u :=
  Quot (CrossRatioRepresentative.setoid (H := H))

/-- Quotient-level Hermitian cross ratio. -/
noncomputable def projectiveCrossRatio : H.CrossRatioPoint -> Complex :=
  Quot.lift (fun X : H.CrossRatioRepresentative => X.value)
    (by
      intro X Y hXY
      exact CrossRatioRepresentative.value_eq_of_equivalent hXY)

/-- Quotient-level exchange of the two ordered endpoint pairs. -/
noncomputable def projectiveCrossRatioPairSwap :
    H.CrossRatioPoint -> H.CrossRatioPoint :=
  Quot.lift
    (fun X : H.CrossRatioRepresentative =>
      Quot.mk (CrossRatioRepresentative.setoid (H := H)) X.pairSwap)
    (by
      intro X Y hXY
      exact Quot.sound
        (CrossRatioRepresentative.pairSwap_equivalent_of_equivalent hXY))

/-- Exchanging the two ordered endpoint pairs conjugates the quotient-level
cross ratio. -/
theorem projectiveCrossRatio_pairSwap_eq_star
    (X : H.CrossRatioPoint) :
    H.projectiveCrossRatio (H.projectiveCrossRatioPairSwap X) =
      star (H.projectiveCrossRatio X) := by
  refine Quot.inductionOn X ?_
  intro R
  exact R.value_pairSwap_eq_star

/-- The quotient-level ordered-pair exchange is an involution. -/
theorem projectiveCrossRatioPairSwap_involutive
    (X : H.CrossRatioPoint) :
    H.projectiveCrossRatioPairSwap (H.projectiveCrossRatioPairSwap X) =
      X := by
  refine Quot.inductionOn X ?_
  intro R
  exact Quot.sound R.pairSwap_pairSwap_equivalent

/-- Quotient-level simultaneous swap of both endpoint pairs. -/
noncomputable def projectiveCrossRatioDoubleSwap :
    H.CrossRatioPoint -> H.CrossRatioPoint :=
  Quot.lift
    (fun X : H.CrossRatioRepresentative =>
      Quot.mk (CrossRatioRepresentative.setoid (H := H)) X.doubleSwap)
    (by
      intro X Y hXY
      exact Quot.sound
        (CrossRatioRepresentative.doubleSwap_equivalent_of_equivalent hXY))

/-- Swapping both endpoint pairs preserves the quotient-level cross ratio. -/
theorem projectiveCrossRatio_doubleSwap_eq
    (X : H.CrossRatioPoint) :
    H.projectiveCrossRatio (H.projectiveCrossRatioDoubleSwap X) =
      H.projectiveCrossRatio X := by
  refine Quot.inductionOn X ?_
  intro R
  exact R.value_doubleSwap_eq

/-- The quotient-level simultaneous endpoint-pair swap is an involution. -/
theorem projectiveCrossRatioDoubleSwap_involutive
    (X : H.CrossRatioPoint) :
    H.projectiveCrossRatioDoubleSwap
      (H.projectiveCrossRatioDoubleSwap X) = X := by
  refine Quot.inductionOn X ?_
  intro R
  exact Quot.sound R.doubleSwap_doubleSwap_equivalent

/-- At quotient level, ordered-pair exchange commutes with simultaneous
endpoint-pair swap. -/
theorem projectiveCrossRatioPairSwap_doubleSwap_commute
    (X : H.CrossRatioPoint) :
    H.projectiveCrossRatioPairSwap
      (H.projectiveCrossRatioDoubleSwap X) =
        H.projectiveCrossRatioDoubleSwap
          (H.projectiveCrossRatioPairSwap X) := by
  refine Quot.inductionOn X ?_
  intro R
  exact Quot.sound
    (CrossRatioRepresentative.equivalent_symm
      R.pairSwap_doubleSwap_equivalent)

/-- Quotient type of nonzero projective cross-ratio quadruples. -/
def NonzeroCrossRatioPoint : Type u :=
  Quot (NonzeroCrossRatioRepresentative.setoid (H := H))

/-- Quotient-level Hermitian cross ratio on the nonzero numerator and
denominator domain. -/
noncomputable def projectiveNonzeroCrossRatio :
    H.NonzeroCrossRatioPoint -> Complex :=
  Quot.lift
    (fun X : H.NonzeroCrossRatioRepresentative => X.value)
    (by
      intro X Y hXY
      exact NonzeroCrossRatioRepresentative.value_eq_of_equivalent hXY)

/-- Quotient-level last-slot swap on the refined nonzero cross-ratio domain. -/
noncomputable def projectiveNonzeroCrossRatioSwapCD :
    H.NonzeroCrossRatioPoint -> H.NonzeroCrossRatioPoint :=
  Quot.lift
    (fun X : H.NonzeroCrossRatioRepresentative =>
      Quot.mk (NonzeroCrossRatioRepresentative.setoid (H := H)) X.swapCD)
    (by
      intro X Y hXY
      exact Quot.sound
        (NonzeroCrossRatioRepresentative.swapCD_equivalent_of_equivalent hXY))

/-- Quotient-level first-two-slot swap on the refined nonzero cross-ratio
domain. -/
noncomputable def projectiveNonzeroCrossRatioSwapAB :
    H.NonzeroCrossRatioPoint -> H.NonzeroCrossRatioPoint :=
  Quot.lift
    (fun X : H.NonzeroCrossRatioRepresentative =>
      Quot.mk (NonzeroCrossRatioRepresentative.setoid (H := H)) X.swapAB)
    (by
      intro X Y hXY
      exact Quot.sound
        (NonzeroCrossRatioRepresentative.swapAB_equivalent_of_equivalent hXY))

/-- Swapping the last two slots inverts the quotient-level cross ratio on the
nonzero numerator/denominator domain. -/
theorem projectiveNonzeroCrossRatio_mul_swapCD_eq_one
    (X : H.NonzeroCrossRatioPoint) :
    H.projectiveNonzeroCrossRatio X *
      H.projectiveNonzeroCrossRatio
        (H.projectiveNonzeroCrossRatioSwapCD X) = 1 := by
  refine Quot.inductionOn X ?_
  intro R
  exact R.value_mul_swapCD_eq_one

/-- The quotient-level last-two-slot swap is an involution on the refined
nonzero cross-ratio domain. -/
theorem projectiveNonzeroCrossRatioSwapCD_involutive
    (X : H.NonzeroCrossRatioPoint) :
    H.projectiveNonzeroCrossRatioSwapCD
      (H.projectiveNonzeroCrossRatioSwapCD X) = X := by
  refine Quot.inductionOn X ?_
  intro R
  exact Quot.sound R.swapCD_swapCD_equivalent

/-- Swapping the first two slots inverts the quotient-level cross ratio on the
nonzero numerator/denominator domain. -/
theorem projectiveNonzeroCrossRatio_mul_swapAB_eq_one
    (X : H.NonzeroCrossRatioPoint) :
    H.projectiveNonzeroCrossRatio X *
      H.projectiveNonzeroCrossRatio
        (H.projectiveNonzeroCrossRatioSwapAB X) = 1 := by
  refine Quot.inductionOn X ?_
  intro R
  exact R.value_mul_swapAB_eq_one

/-- The quotient-level first-two-slot swap is an involution on the refined
nonzero cross-ratio domain. -/
theorem projectiveNonzeroCrossRatioSwapAB_involutive
    (X : H.NonzeroCrossRatioPoint) :
    H.projectiveNonzeroCrossRatioSwapAB
      (H.projectiveNonzeroCrossRatioSwapAB X) = X := by
  refine Quot.inductionOn X ?_
  intro R
  exact Quot.sound R.swapAB_swapAB_equivalent

/-- At quotient level, the refined first-pair and last-pair endpoint swaps
commute. -/
theorem projectiveNonzeroCrossRatioSwapAB_swapCD_commute
    (X : H.NonzeroCrossRatioPoint) :
    H.projectiveNonzeroCrossRatioSwapAB
      (H.projectiveNonzeroCrossRatioSwapCD X) =
        H.projectiveNonzeroCrossRatioSwapCD
          (H.projectiveNonzeroCrossRatioSwapAB X) := by
  refine Quot.inductionOn X ?_
  intro R
  exact Quot.sound
    (NonzeroCrossRatioRepresentative.equivalent_symm
      R.swapAB_swapCD_equivalent)

/-- The combined refined endpoint swaps preserve the quotient-level cross-ratio
value. -/
theorem projectiveNonzeroCrossRatio_swapAB_swapCD_eq
    (X : H.NonzeroCrossRatioPoint) :
    H.projectiveNonzeroCrossRatio
      (H.projectiveNonzeroCrossRatioSwapCD
        (H.projectiveNonzeroCrossRatioSwapAB X)) =
        H.projectiveNonzeroCrossRatio X := by
  refine Quot.inductionOn X ?_
  intro R
  exact R.value_swapAB_swapCD_eq

/-- A predicate on representatives that is stable under nonzero rescaling. -/
structure ScaleStablePredicate where
  pred : H.V -> Prop
  scale_stable :
    ∀ {lam : Complex} {z : H.V},
      scalarWeight lam ≠ 0 -> pred z -> pred (H.smul lam z)

namespace ScaleStablePredicate

variable {H}

/-- A representative in a stable stratum. -/
structure Representative (S : H.ScaleStablePredicate) where
  vec : H.V
  mem : S.pred vec

/-- Rescale a stratum representative by a nonzero projective scalar. -/
def rescale {S : H.ScaleStablePredicate}
    (R : S.Representative) (lam : Complex)
    (hlam : scalarWeight lam ≠ 0) : S.Representative where
  vec := H.smul lam R.vec
  mem := S.scale_stable hlam R.mem

/-- Two stratum representatives are equivalent when their underlying vectors
are projectively equivalent. -/
def Equivalent {S : H.ScaleStablePredicate}
    (R Q : S.Representative) : Prop :=
  H.ProjectivelyEquivalent R.vec Q.vec

theorem equivalent_refl {S : H.ScaleStablePredicate}
    (R : S.Representative) :
    Equivalent R R :=
  H.projectivelyEquivalent_refl R.vec

theorem equivalent_symm {S : H.ScaleStablePredicate}
    {R Q : S.Representative} (hRQ : Equivalent R Q) :
    Equivalent Q R :=
  H.projectivelyEquivalent_symm hRQ

theorem equivalent_trans {S : H.ScaleStablePredicate}
    {R Q T : S.Representative}
    (hRQ : Equivalent R Q) (hQT : Equivalent Q T) :
    Equivalent R T :=
  H.projectivelyEquivalent_trans hRQ hQT

/-- Setoid for a stable projective stratum. -/
def setoid (S : H.ScaleStablePredicate) : Setoid S.Representative where
  r := Equivalent
  iseqv := {
    refl := equivalent_refl
    symm := by
      intro _ _ h
      exact equivalent_symm h
    trans := by
      intro _ _ _ h₁ h₂
      exact equivalent_trans h₁ h₂
  }

/-- Projective quotient of a stable stratum. -/
def Point (S : H.ScaleStablePredicate) : Type u :=
  Quot S.setoid

theorem rescale_equivalent {S : H.ScaleStablePredicate}
    (R : S.Representative) (lam : Complex)
    (hlam : scalarWeight lam ≠ 0) :
    Equivalent R (rescale R lam hlam) := by
  refine ⟨lam, hlam, rfl⟩

end ScaleStablePredicate

/-- Stable null cone predicate. -/
def nullPredicate : H.ScaleStablePredicate where
  pred := fun z => H.diagonal z = 0
  scale_stable := by
    intro lam z hlam hz
    rw [H.diagonal_smul, hz, mul_zero]

/-- Stable negative cone predicate. -/
def negativePredicate : H.ScaleStablePredicate where
  pred := fun z => H.diagonalReal z < 0
  scale_stable := by
    intro lam z hlam hz
    rw [H.diagonalReal_smul']
    exact mul_neg_of_pos_of_neg (H.scalarWeightReal_pos_of_ne_zero hlam) hz

/-- Stable positive cone predicate. -/
def positivePredicate : H.ScaleStablePredicate where
  pred := fun z => 0 < H.diagonalReal z
  scale_stable := by
    intro lam z hlam hz
    rw [H.diagonalReal_smul']
    exact mul_pos (H.scalarWeightReal_pos_of_ne_zero hlam) hz

/-- Projective null boundary points. -/
abbrev NullProjectivePoint : Type u :=
  H.nullPredicate.Point

/-- Projective negative points, the abstract quotient model for `CH2`. -/
abbrev NegativeProjectivePoint : Type u :=
  H.negativePredicate.Point

/-- Projective positive points, used as polar representatives for complex
geodesics and boundary chains. -/
abbrev PositiveProjectivePoint : Type u :=
  H.positivePredicate.Point

/-- A positive representative has nonzero Hermitian diagonal. -/
theorem diagonal_ne_zero_of_positive
    {z : H.V} (hz : H.positivePredicate.pred z) :
    H.diagonal z ≠ 0 := by
  intro hzero
  have hreal : H.diagonalReal z = 0 := by
    change (H.diagonal z).re = 0
    rw [hzero]
    rfl
  change 0 < H.diagonalReal z at hz
  rw [hreal] at hz
  exact (lt_irrefl (0 : ℝ)) hz

/-- The pair denominator of two positive representatives is nonzero. -/
theorem pairDenominator_ne_zero_of_positive
    (p q : H.positivePredicate.Representative) :
    H.pairDenominator p.vec q.vec ≠ 0 := by
  unfold pairDenominator
  exact mul_ne_zero
    (H.diagonal_ne_zero_of_positive p.mem)
    (H.diagonal_ne_zero_of_positive q.mem)

/-!
## Polar spread

Positive projective points are polar vectors for complex geodesics.  Their
Hermitian spread is simply the non-null pair quadrance of the two polar
representatives.  This section makes that identification quotient-level.
-/

/-- A pair of positive polar representatives. -/
structure PositivePolePairRepresentative where
  left : H.positivePredicate.Representative
  right : H.positivePredicate.Representative

namespace PositivePolePairRepresentative

variable {H}

/-- The associated non-null pair representative. -/
def toNonNullPairRepresentative
    (P : H.PositivePolePairRepresentative) :
    H.NonNullPairRepresentative where
  left := P.left.vec
  right := P.right.vec
  denominator_ne_zero :=
    H.pairDenominator_ne_zero_of_positive P.left P.right

/-- Polar-pair eta is the ordinary pair eta of the positive polar vectors. -/
noncomputable def polarEta
    (P : H.PositivePolePairRepresentative) : Complex :=
  P.toNonNullPairRepresentative.eta

/-- Hermitian polar spread: quadrance of positive polar vectors. -/
noncomputable def polarSpread
    (P : H.PositivePolePairRepresentative) : Complex :=
  P.toNonNullPairRepresentative.quadrance

/-- The polar spread is definitionally the non-null pair quadrance of the
polar representatives. -/
theorem polarSpread_eq_pairQuadrance
    (P : H.PositivePolePairRepresentative) :
    P.polarSpread = H.quadrance P.left.vec P.right.vec :=
  rfl

/-- Equivalence of positive pole pairs under independent projective rescaling
of the two poles. -/
def Equivalent
    (P Q : H.PositivePolePairRepresentative) : Prop :=
  H.ProjectivelyEquivalent P.left.vec Q.left.vec ∧
    H.ProjectivelyEquivalent P.right.vec Q.right.vec

theorem equivalent_refl
    (P : H.PositivePolePairRepresentative) :
    Equivalent P P :=
  ⟨H.projectivelyEquivalent_refl P.left.vec,
    H.projectivelyEquivalent_refl P.right.vec⟩

theorem equivalent_symm
    {P Q : H.PositivePolePairRepresentative}
    (hPQ : Equivalent P Q) :
    Equivalent Q P :=
  ⟨H.projectivelyEquivalent_symm hPQ.1,
    H.projectivelyEquivalent_symm hPQ.2⟩

theorem equivalent_trans
    {P Q R : H.PositivePolePairRepresentative}
    (hPQ : Equivalent P Q) (hQR : Equivalent Q R) :
    Equivalent P R :=
  ⟨H.projectivelyEquivalent_trans hPQ.1 hQR.1,
    H.projectivelyEquivalent_trans hPQ.2 hQR.2⟩

/-- Setoid for positive polar pairs. -/
def setoid : Setoid H.PositivePolePairRepresentative where
  r := Equivalent
  iseqv := {
    refl := equivalent_refl
    symm := by
      intro _ _ h
      exact equivalent_symm h
    trans := by
      intro _ _ _ h₁ h₂
      exact equivalent_trans h₁ h₂
  }

/-- Positive-pole pair equivalence maps to non-null pair equivalence. -/
theorem toNonNullPairRepresentative_equivalent
    {P Q : H.PositivePolePairRepresentative}
    (hPQ : Equivalent P Q) :
    NonNullPairRepresentative.Equivalent
      P.toNonNullPairRepresentative Q.toNonNullPairRepresentative :=
  hPQ

theorem polarEta_eq_of_equivalent
    {P Q : H.PositivePolePairRepresentative}
    (hPQ : Equivalent P Q) :
    P.polarEta = Q.polarEta :=
  NonNullPairRepresentative.eta_eq_of_equivalent
    (toNonNullPairRepresentative_equivalent hPQ)

theorem polarSpread_eq_of_equivalent
    {P Q : H.PositivePolePairRepresentative}
    (hPQ : Equivalent P Q) :
    P.polarSpread = Q.polarSpread :=
  NonNullPairRepresentative.quadrance_eq_of_equivalent
    (toNonNullPairRepresentative_equivalent hPQ)

end PositivePolePairRepresentative

/-- Quotient type of positive polar pairs. -/
def PositivePolePairPoint : Type u :=
  Quot (PositivePolePairRepresentative.setoid (H := H))

/-- Quotient-level positive-pole pair maps into the existing non-null pair
quotient. -/
noncomputable def positivePolePairToNonNullPairPoint :
    H.PositivePolePairPoint -> H.NonNullPairPoint :=
  Quot.lift
    (fun P : H.PositivePolePairRepresentative =>
      Quot.mk (NonNullPairRepresentative.setoid (H := H))
        P.toNonNullPairRepresentative)
    (by
      intro P Q hPQ
      exact Quot.sound
        (PositivePolePairRepresentative.toNonNullPairRepresentative_equivalent
          hPQ))

/-- Quotient-level polar eta. -/
noncomputable def projectivePolarEta :
    H.PositivePolePairPoint -> Complex :=
  Quot.lift (fun P : H.PositivePolePairRepresentative => P.polarEta)
    (by
      intro P Q hPQ
      exact PositivePolePairRepresentative.polarEta_eq_of_equivalent hPQ)

/-- Quotient-level Hermitian spread between positive polar hyperplanes. -/
noncomputable def projectivePolarSpread :
    H.PositivePolePairPoint -> Complex :=
  Quot.lift (fun P : H.PositivePolePairRepresentative => P.polarSpread)
    (by
      intro P Q hPQ
      exact PositivePolePairRepresentative.polarSpread_eq_of_equivalent hPQ)

/-- Projective polar spread is exactly the existing projective quadrance of
the associated non-null pair of polar vectors. -/
theorem projectivePolarSpread_eq_projectiveQuadrance
    (P : H.PositivePolePairPoint) :
    H.projectivePolarSpread P =
      H.projectiveQuadrance (H.positivePolePairToNonNullPairPoint P) := by
  refine Quot.inductionOn P ?_
  intro R
  rfl

/-- Representative-level point of a complex geodesic determined by a positive
polar vector. -/
structure PositivePoleGeodesicRepresentative where
  pole : H.positivePredicate.Representative
  point : H.negativePredicate.Representative
  polar_incidence : H.h point.vec pole.vec = 0

namespace PositivePoleGeodesicRepresentative

variable {H}

/-- Rescale both the positive pole and the negative point. -/
def rescale (G : H.PositivePoleGeodesicRepresentative)
    (lam_pole lam_point : Complex)
    (hpole : scalarWeight lam_pole ≠ 0)
    (hpoint : scalarWeight lam_point ≠ 0) :
    H.PositivePoleGeodesicRepresentative where
  pole := ScaleStablePredicate.rescale G.pole lam_pole hpole
  point := ScaleStablePredicate.rescale G.point lam_point hpoint
  polar_incidence := by
    change H.h (H.smul lam_point G.point.vec) (H.smul lam_pole G.pole.vec) = 0
    rw [H.h_smul_left, H.h_smul_right, G.polar_incidence, mul_zero, mul_zero]

/-- Equivalence of positive-pole geodesic representatives under independent
projective rescaling of pole and point. -/
def Equivalent
    (G K : H.PositivePoleGeodesicRepresentative) : Prop :=
  H.ProjectivelyEquivalent G.pole.vec K.pole.vec ∧
    H.ProjectivelyEquivalent G.point.vec K.point.vec

theorem equivalent_refl (G : H.PositivePoleGeodesicRepresentative) :
    Equivalent G G :=
  ⟨H.projectivelyEquivalent_refl G.pole.vec,
    H.projectivelyEquivalent_refl G.point.vec⟩

theorem equivalent_symm {G K : H.PositivePoleGeodesicRepresentative}
    (hGK : Equivalent G K) :
    Equivalent K G :=
  ⟨H.projectivelyEquivalent_symm hGK.1,
    H.projectivelyEquivalent_symm hGK.2⟩

theorem equivalent_trans {G K L : H.PositivePoleGeodesicRepresentative}
    (hGK : Equivalent G K) (hKL : Equivalent K L) :
    Equivalent G L :=
  ⟨H.projectivelyEquivalent_trans hGK.1 hKL.1,
    H.projectivelyEquivalent_trans hGK.2 hKL.2⟩

/-- Setoid for quotient-level positive-pole geodesic points. -/
def setoid : Setoid H.PositivePoleGeodesicRepresentative where
  r := Equivalent
  iseqv := {
    refl := equivalent_refl
    symm := by
      intro _ _ h
      exact equivalent_symm h
    trans := by
      intro _ _ _ h₁ h₂
      exact equivalent_trans h₁ h₂
  }

theorem rescale_equivalent (G : H.PositivePoleGeodesicRepresentative)
    (lam_pole lam_point : Complex)
    (hpole : scalarWeight lam_pole ≠ 0)
    (hpoint : scalarWeight lam_point ≠ 0) :
    Equivalent G (G.rescale lam_pole lam_point hpole hpoint) :=
  ⟨⟨lam_pole, hpole, rfl⟩, ⟨lam_point, hpoint, by rfl⟩⟩

end PositivePoleGeodesicRepresentative

/-- Quotient-level point of a complex geodesic determined by a positive pole. -/
def PositivePoleGeodesicPoint : Type u :=
  Quot (PositivePoleGeodesicRepresentative.setoid (H := H))

/-- Representative-level point of a boundary chain determined by a positive
polar vector. -/
structure PositivePoleBoundaryChainRepresentative where
  pole : H.positivePredicate.Representative
  boundaryPoint : H.nullPredicate.Representative
  polar_incidence : H.h boundaryPoint.vec pole.vec = 0

namespace PositivePoleBoundaryChainRepresentative

variable {H}

/-- Rescale both the positive pole and the null boundary point. -/
def rescale (C : H.PositivePoleBoundaryChainRepresentative)
    (lam_pole lam_boundary : Complex)
    (hpole : scalarWeight lam_pole ≠ 0)
    (hboundary : scalarWeight lam_boundary ≠ 0) :
    H.PositivePoleBoundaryChainRepresentative where
  pole := ScaleStablePredicate.rescale C.pole lam_pole hpole
  boundaryPoint := ScaleStablePredicate.rescale C.boundaryPoint lam_boundary hboundary
  polar_incidence := by
    change
      H.h (H.smul lam_boundary C.boundaryPoint.vec)
        (H.smul lam_pole C.pole.vec) = 0
    rw [H.h_smul_left, H.h_smul_right, C.polar_incidence, mul_zero, mul_zero]

/-- Equivalence of positive-pole boundary-chain representatives under
independent projective rescaling of pole and boundary point. -/
def Equivalent
    (C D : H.PositivePoleBoundaryChainRepresentative) : Prop :=
  H.ProjectivelyEquivalent C.pole.vec D.pole.vec ∧
    H.ProjectivelyEquivalent C.boundaryPoint.vec D.boundaryPoint.vec

theorem equivalent_refl (C : H.PositivePoleBoundaryChainRepresentative) :
    Equivalent C C :=
  ⟨H.projectivelyEquivalent_refl C.pole.vec,
    H.projectivelyEquivalent_refl C.boundaryPoint.vec⟩

theorem equivalent_symm {C D : H.PositivePoleBoundaryChainRepresentative}
    (hCD : Equivalent C D) :
    Equivalent D C :=
  ⟨H.projectivelyEquivalent_symm hCD.1,
    H.projectivelyEquivalent_symm hCD.2⟩

theorem equivalent_trans {C D E : H.PositivePoleBoundaryChainRepresentative}
    (hCD : Equivalent C D) (hDE : Equivalent D E) :
    Equivalent C E :=
  ⟨H.projectivelyEquivalent_trans hCD.1 hDE.1,
    H.projectivelyEquivalent_trans hCD.2 hDE.2⟩

/-- Setoid for quotient-level positive-pole boundary-chain points. -/
def setoid : Setoid H.PositivePoleBoundaryChainRepresentative where
  r := Equivalent
  iseqv := {
    refl := equivalent_refl
    symm := by
      intro _ _ h
      exact equivalent_symm h
    trans := by
      intro _ _ _ h₁ h₂
      exact equivalent_trans h₁ h₂
  }

theorem rescale_equivalent (C : H.PositivePoleBoundaryChainRepresentative)
    (lam_pole lam_boundary : Complex)
    (hpole : scalarWeight lam_pole ≠ 0)
    (hboundary : scalarWeight lam_boundary ≠ 0) :
    Equivalent C (C.rescale lam_pole lam_boundary hpole hboundary) :=
  ⟨⟨lam_pole, hpole, rfl⟩, ⟨lam_boundary, hboundary, by rfl⟩⟩

end PositivePoleBoundaryChainRepresentative

/-- Quotient-level point of a boundary chain determined by a positive pole. -/
def PositivePoleBoundaryChainPoint : Type u :=
  Quot (PositivePoleBoundaryChainRepresentative.setoid (H := H))

end ProjectiveHermitianForm

end UniversalHermitianClosureGeometryCH2
end Drk
