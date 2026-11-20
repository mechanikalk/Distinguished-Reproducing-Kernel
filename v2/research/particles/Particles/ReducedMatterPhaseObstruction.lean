import Particles.ModeCycleParity
import Particles.MatterConstantQuotient

/-! Tests for phase-labelled copies after removing the constant section.
The obstruction comes from the actual successor square and the surviving
opposite parities, rather than a new selection or representation premise. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ReducedMatterPhaseObstruction
open Particles.UnitaryTools Particles.MatterRepresentation Particles.MatterDecomposition
open Particles.ModeCycleParity
open Drk.FPL.CompactCubicSections

/-- The existing section transport gives the computed parity of every homogeneous block. -/
theorem parity_homogeneous (d : Fin 4) (c : Coeff) (hc : Supported d c) :
    parity (coordinates c) = (-1 : ℂ)^d.val • coordinates c := by
  apply Subtype.ext
  funext v
  change synthesis c ((-1 : Matrix FrameIndex FrameIndex ℂ).conjTranspose.mulVec v) =
    (-1 : ℂ)^d.val * synthesis c v
  have h := (supported_iff_homogeneous d c).mp hc (-1) v
  simpa only [Matrix.conjTranspose_neg, Matrix.conjTranspose_one,
    Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul] using h

theorem parity_block (d : Fin 4) (c : Block d) :
    parity (coordinates (includeBlock d c)) =
      (-1 : ℂ)^d.val • coordinates (includeBlock d c) :=
  parity_homogeneous d _ (include_supported d c)

/-- Every monomial is in its calculated total-degree block. -/
theorem monomial_supported (i : Fin 10) : Supported (degree i) (Pi.single i (1 : ℂ)) := by
  intro j hj
  have hji : j ≠ i := by intro h; subst j; exact hj rfl
  simp [hji]

theorem linear_parity : parity (coordinates (Pi.single (1 : Fin 10) (1 : ℂ))) =
    (-1 : ℂ) • coordinates (Pi.single (1 : Fin 10) (1 : ℂ)) := by
  simpa [degree, firstDegree, secondDegree] using
    parity_homogeneous (degree 1) _ (monomial_supported 1)

theorem quadratic_parity : parity (coordinates (Pi.single (2 : Fin 10) (1 : ℂ))) =
    (1 : ℂ) • coordinates (Pi.single (2 : Fin 10) (1 : ℂ)) := by
  simpa [degree, firstDegree, secondDegree] using
    parity_homogeneous (degree 2) _ (monomial_supported 2)

open Particles.MatterConstantQuotient

variable (Index : Type*)

/-- Equivariance of a proposed quotient realization pulls back along the actual quotient map. -/
theorem composed_equivariant
    (L : Reduced →ₗ[ℂ] (ModeOrbit.Orbit Index → ℂ))
    (he : ∀ (p : DeterminantComparison.Group) v,
      L (action p v) = ModeMatrixCoefficients.functionAction Index p (L v))
    (p : DeterminantComparison.Group) (f : Matter) :
    (L.comp quotientMap) (comparisonRepresentation p f) =
      ModeMatrixCoefficients.functionAction Index p ((L.comp quotientMap) f) := by
  change L (quotientMap (comparisonRepresentation p f)) = _
  rw [quotientMap_equivariant]
  exact he p (quotientMap f)

/-- Every entire surviving degree block with incompatible parity is annihilated. -/
theorem degree_phase_selection
    (L : Reduced →ₗ[ℂ] (ModeOrbit.Orbit Index → ℂ))
    (he : ∀ (p : DeterminantComparison.Group) v,
      L (action p v) = ModeMatrixCoefficients.functionAction Index p (L v))
    (z : ℂ) (hp : ∀ v m, L v (ModeOrbit.successor Index m) = z * L v m)
    (d : Fin 4) (hd : (-1 : ℂ)^d.val ≠ z^2) (c : Block d) :
    L (quotientMap (coordinates (includeBlock d c))) = 0 :=
  incompatible_phase_kills_vector Index (L.comp quotientMap)
    (composed_equivariant Index L he) z (fun f m => hp (quotientMap f) m)
    _ _ (parity_block d c) hd

/-- A surviving parity vector in an injective realization forces its parity
to equal the square of the proposed successor phase. -/
theorem phase_square_of_injective
    (L : Reduced →ₗ[ℂ] (ModeOrbit.Orbit Index → ℂ))
    (he : ∀ (p : DeterminantComparison.Group) v,
      L (action p v) = ModeMatrixCoefficients.functionAction Index p (L v))
    (z : ℂ) (hp : ∀ v m, L v (ModeOrbit.successor Index m) = z * L v m)
    (hL : Function.Injective L) (f : Matter) (epsilon : ℂ)
    (hf : parity f = epsilon • f) (hq : quotientMap f ≠ 0) : epsilon = z^2 := by
  by_contra hne
  have hz := incompatible_phase_kills_vector Index (L.comp quotientMap)
    (composed_equivariant Index L he) z (fun g m => hp (quotientMap g) m)
    f epsilon hf hne
  exact hq (hL (hz.trans (map_zero L).symm))

/-- Removing constants does not permit a whole reduced-matter copy with any
single successor phase. Linear and quadratic monomials both survive, while
their forced square characters are opposite. -/
theorem reduced_no_single_phase_embedding
    (L : Reduced →ₗ[ℂ] (ModeOrbit.Orbit Index → ℂ))
    (he : ∀ (p : DeterminantComparison.Group) v,
      L (action p v) = ModeMatrixCoefficients.functionAction Index p (L v))
    (z : ℂ) (hp : ∀ v m, L v (ModeOrbit.successor Index m) = z * L v m) :
    ¬ Function.Injective L := by
  intro hL
  have hodd := phase_square_of_injective Index L he z hp hL
    _ (-1) linear_parity (quotientMap_monomial_ne_zero 1 (by decide))
  have heven := phase_square_of_injective Index L he z hp hL
    _ 1 quadratic_parity (quotientMap_monomial_ne_zero 2 (by decide))
  have h : (-1 : ℂ) = 1 := hodd.trans heven.symm
  norm_num at h

/-- The existence claim being tested, with the already derived quotient action
and actual full-mode successor made explicit. -/
def RealizedInPhase (z : ℂ) : Prop :=
  ∃ L : Reduced →ₗ[ℂ] (ModeOrbit.Orbit Index → ℂ), Function.Injective L ∧
    (∀ (p : DeterminantComparison.Group) v,
      L (action p v) = ModeMatrixCoefficients.functionAction Index p (L v)) ∧
    ∀ v m, L v (ModeOrbit.successor Index m) = z * L v m

/-- No additional hypothesis on the phase or the content index is needed. -/
theorem not_realized_in_phase (z : ℂ) : ¬ RealizedInPhase Index z := by
  rintro ⟨L, hL, he, hp⟩
  exact reduced_no_single_phase_embedding Index L he z hp hL

theorem no_four_cycle_phase_copy (k : Fin 4) :
    ¬ RealizedInPhase Index (FourCycleSectors.phase k) := not_realized_in_phase Index _

end Particles.ReducedMatterPhaseObstruction
