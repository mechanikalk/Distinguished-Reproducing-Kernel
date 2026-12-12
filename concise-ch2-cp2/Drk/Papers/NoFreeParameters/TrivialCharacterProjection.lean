import Drk.Papers.NoFreeParameters.HyperbolicBoost
import Drk.Papers.NoFreeParameters.ArithmeticCharacterChannels
import Mathlib.Tactic

/-!
The proposed conjugation action on kernel sections is conjugate-linear.
This module constructs its real-linear projections on chart functions and
checks the actual degree-three real boost transport. No completed RKHS,
arithmetic Galois action, unitary complex projection, or Riemann phase
extraction is asserted.

Commutation with a real flow does not give commutation of a conjugate-linear
involution with its complex Hamiltonian. The final algebraic calculation
keeps the factor `-I` in `H = -I L` and proves the resulting sign change.
-/

noncomputable section
namespace Drk.FPL.TrivialCharacterProjection

open KernelJetCarrier ProjectiveKernelTransport

/-- Chart functions; analytic membership in a Bergman space is not assumed. -/
-- Review role: SUPPORT | TrivialCharacterProjection.Section
abbrev Section (n : Type*) := (n → ℂ) → ℂ

/-- Coordinatewise conjugation of a chart point. -/
-- Review role: SUPPORT | TrivialCharacterProjection.conjugatePoint
def conjugatePoint {n : Type*} (z : n → ℂ) : n → ℂ := fun j => star (z j)

variable {n : Type*}

-- Review role: SUPPORT | TrivialCharacterProjection.conjugatePoint_involutive
@[simp] theorem conjugatePoint_involutive (z : n → ℂ) :
    conjugatePoint (conjugatePoint z) = z := by
  funext j
  simp [conjugatePoint]

/-- The natural lift of coordinate conjugation to chart functions. Its name
records the proposed construction, not an identification with an arithmetic action. -/
-- Review role: SUPPORT | TrivialCharacterProjection.galoisInvolution
def galoisInvolution (f : Section n) : Section n :=
  fun z => star (f (conjugatePoint z))

-- Review role: BRIDGE | TrivialCharacterProjection.galois_involutive
@[simp] theorem galois_involutive (f : Section n) :
    galoisInvolution (galoisInvolution f) = f := by
  funext z
  simp [galoisInvolution]

-- Review role: SUPPORT | TrivialCharacterProjection.galois_add
theorem galois_add (f g : Section n) :
    galoisInvolution (f + g) = galoisInvolution f + galoisInvolution g := by
  funext z
  simp [galoisInvolution]

/-- Complex scalars are conjugated, rather than preserved. -/
-- Review role: BRIDGE | TrivialCharacterProjection.galois_smul
theorem galois_smul (a : ℂ) (f : Section n) :
    galoisInvolution (a • f) = star a • galoisInvolution f := by
  funext z
  simp [galoisInvolution]

/-- Conjugation is a linear operator over the real scalar field. -/
-- Review role: SUPPORT | TrivialCharacterProjection.galoisRealLinear
def galoisRealLinear : Section n →ₗ[ℝ] Section n where
  toFun := galoisInvolution
  map_add' := galois_add
  map_smul' a f := by
    funext z
    simp [galoisInvolution]

/-- Even the constant section witnesses failure of complex linearity. -/
-- Review role: BRIDGE | TrivialCharacterProjection.galois_not_complex_linear
theorem galois_not_complex_linear :
    ¬ ∃ T : Section n →ₗ[ℂ] Section n, ∀ f, T f = galoisInvolution f := by
  rintro ⟨T, hT⟩
  have h := T.map_smul Complex.I (fun _ => (1 : ℂ))
  rw [hT, hT] at h
  have hz := congrFun h (0 : n → ℂ)
  have hi := congrArg Complex.im hz
  norm_num [galoisInvolution, Complex.star_def] at hi

/-- The plus projection is linear over `ℝ`; it is not a complex character channel. -/
-- Review role: SUPPORT | TrivialCharacterProjection.trivialProjector
def trivialProjector : Section n →ₗ[ℝ] Section n :=
  (1 / 2 : ℝ) • (LinearMap.id + galoisRealLinear)

/-- The minus projection of the same real structure. -/
-- Review role: SUPPORT | TrivialCharacterProjection.nontrivialProjector
def nontrivialProjector : Section n →ₗ[ℝ] Section n :=
  (1 / 2 : ℝ) • (LinearMap.id - galoisRealLinear)

-- Review role: SUPPORT | TrivialCharacterProjection.trivialProjector_apply
theorem trivialProjector_apply (f : Section n) :
    trivialProjector f = (1 / 2 : ℝ) • (f + galoisInvolution f) := rfl

-- Review role: SUPPORT | TrivialCharacterProjection.nontrivialProjector_apply
theorem nontrivialProjector_apply (f : Section n) :
    nontrivialProjector f = (1 / 2 : ℝ) • (f - galoisInvolution f) := rfl

-- Review role: BRIDGE | TrivialCharacterProjection.galois_trivialProjector
theorem galois_trivialProjector (f : Section n) :
    galoisInvolution (trivialProjector f) = trivialProjector f := by
  change galoisRealLinear (trivialProjector f) = _
  rw [trivialProjector_apply, map_smul, map_add]
  change (1 / 2 : ℝ) • (galoisInvolution f + galoisInvolution (galoisInvolution f)) = _
  rw [galois_involutive, add_comm, ← trivialProjector_apply]

-- Review role: BRIDGE | TrivialCharacterProjection.galois_nontrivialProjector
theorem galois_nontrivialProjector (f : Section n) :
    galoisInvolution (nontrivialProjector f) = -nontrivialProjector f := by
  change galoisRealLinear (nontrivialProjector f) = _
  rw [nontrivialProjector_apply, map_smul, map_sub]
  change (1 / 2 : ℝ) • (galoisInvolution f - galoisInvolution (galoisInvolution f)) = _
  rw [galois_involutive]
  funext z
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

-- Review role: BRIDGE | TrivialCharacterProjection.projectors_sum
theorem projectors_sum (f : Section n) : trivialProjector f + nontrivialProjector f = f := by
  rw [trivialProjector_apply, nontrivialProjector_apply]
  funext z
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

-- Review role: BRIDGE | TrivialCharacterProjection.trivialProjector_idempotent
theorem trivialProjector_idempotent (f : Section n) :
    trivialProjector (trivialProjector f) = trivialProjector f := by
  rw [trivialProjector_apply, galois_trivialProjector]
  module

-- Review role: BRIDGE | TrivialCharacterProjection.nontrivialProjector_idempotent
theorem nontrivialProjector_idempotent (f : Section n) :
    nontrivialProjector (nontrivialProjector f) = nontrivialProjector f := by
  rw [nontrivialProjector_apply, galois_nontrivialProjector]
  module

/-- These are complementary projections of a real vector space. -/
-- Review role: BRIDGE | TrivialCharacterProjection.projectors_complementary
theorem projectors_complementary (f : Section n) :
    trivialProjector (nontrivialProjector f) = 0 ∧
      nontrivialProjector (trivialProjector f) = 0 := by
  constructor
  · rw [trivialProjector_apply, galois_nontrivialProjector]
    rw [add_neg_cancel]
    exact smul_zero (1 / 2 : ℝ)
  · rw [nontrivialProjector_apply, galois_trivialProjector]
    rw [sub_self]
    exact smul_zero (1 / 2 : ℝ)

/-- Multiplication by `I` exchanges the real sectors. -/
-- Review role: BRIDGE | TrivialCharacterProjection.I_swaps_projectors
theorem I_swaps_projectors (f : Section n) :
    trivialProjector (Complex.I • f) = Complex.I • nontrivialProjector f ∧
      nontrivialProjector (Complex.I • f) = Complex.I • trivialProjector f := by
  constructor <;>
    rw [trivialProjector_apply, nontrivialProjector_apply, galois_smul] <;>
    funext z <;>
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      Complex.real_smul, Complex.star_def, Complex.conj_I,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] <;> ring

section Kernel
variable [Fintype n]

-- Review role: BRIDGE | TrivialCharacterProjection.overlap_conjugate
theorem overlap_conjugate (z w : n → ℂ) :
    overlap (conjugatePoint z) (conjugatePoint w) = star (overlap z w) := by
  simp [overlap, conjugatePoint]

/-- The kernel Gram values are conjugated, not fixed as complex numbers. -/
-- Review role: BRIDGE | TrivialCharacterProjection.kernel_conjugate
theorem kernel_conjugate (compact : Bool) (p : ℕ) (z w : n → ℂ) :
    kernel compact p (conjugatePoint z) (conjugatePoint w) = star (kernel compact p z w) := by
  cases compact <;> simp [kernel, overlap_conjugate]

/-- The requested coherent-section rule is implemented by a conjugate-linear action. -/
-- Review role: BRIDGE | TrivialCharacterProjection.galois_kernelSection
theorem galois_kernelSection (compact : Bool) (p : ℕ) (w : n → ℂ) :
    galoisInvolution (kernelSection compact p w) =
      kernelSection compact p (conjugatePoint w) := by
  funext z
  simpa [galoisInvolution, kernelSection] using
    (kernel_conjugate compact p (conjugatePoint z) w).symm

end Kernel

/-- The actual boost denominator has real coefficients. -/
-- Review role: BRIDGE | TrivialCharacterProjection.boost_denominator_conjugate
theorem boost_denominator_conjugate (t : ℝ) (z : Fin 2 → ℂ) :
    denominator (HyperbolicBoost.boost t) (conjugatePoint z) =
      star (denominator (HyperbolicBoost.boost t) z) := by
  rw [HyperbolicBoost.denominator_formula, HyperbolicBoost.denominator_formula]
  simp only [conjugatePoint, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
    mul_comm]

/-- Coordinate conjugation commutes with the actual projective boost. -/
-- Review role: BRIDGE | TrivialCharacterProjection.boost_projective_conjugate
theorem boost_projective_conjugate (t : ℝ) (z : Fin 2 → ℂ) :
    projective (HyperbolicBoost.boost t) (conjugatePoint z) =
      conjugatePoint (projective (HyperbolicBoost.boost t) z) := by
  obtain ⟨h0, h1⟩ := HyperbolicBoost.projective_coordinates t z
  obtain ⟨hc0, hc1⟩ := HyperbolicBoost.projective_coordinates t (conjugatePoint z)
  funext j
  change projective (HyperbolicBoost.boost t) (conjugatePoint z) j =
    star (projective (HyperbolicBoost.boost t) z j)
  fin_cases j
  · change projective (HyperbolicBoost.boost t) (conjugatePoint z) 0 =
      star (projective (HyperbolicBoost.boost t) z 0)
    rw [hc0, h0]
    simp only [conjugatePoint, star_div₀, star_add, star_mul,
      Complex.star_def, Complex.conj_ofReal, mul_comm]
  · change projective (HyperbolicBoost.boost t) (conjugatePoint z) 1 =
      star (projective (HyperbolicBoost.boost t) z 1)
    rw [hc1, h1]
    simp only [conjugatePoint, star_div₀, star_add, star_mul,
      Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- The same commutation includes the line multiplier of the section pullback. -/
-- Review role: BRIDGE | TrivialCharacterProjection.boost_pullback_conjugate
theorem boost_pullback_conjugate (compact : Bool) (p : ℕ) (t : ℝ)
    (f : Section (Fin 2)) :
    galoisInvolution (chartPullback compact p (HyperbolicBoost.boost t) f) =
      chartPullback compact p (HyperbolicBoost.boost t) (galoisInvolution f) := by
  funext z
  simp only [galoisInvolution, chartPullback]
  rw [boost_denominator_conjugate, boost_projective_conjugate]
  cases compact <;> simp [sectionMultiplier]

/-- The manuscript's inverse-boost convention, including its degree-three multiplier. -/
-- Review role: SUPPORT | TrivialCharacterProjection.boostTransport
def boostTransport (t : ℝ) : Section (Fin 2) →ₗ[ℂ] Section (Fin 2) where
  toFun := chartPullback false 3 (HyperbolicBoost.boost (-t))
  map_add' f g := by
    funext z
    simp [chartPullback, mul_add]
  map_smul' a f := by
    funext z
    simp [chartPullback, mul_left_comm]

/-- The boost commutes with the conjugate-linear involution as real operators. -/
-- Review role: BRIDGE | TrivialCharacterProjection.boost_commutes_galois
theorem boost_commutes_galois (t : ℝ) (f : Section (Fin 2)) :
    boostTransport t (galoisInvolution f) = galoisInvolution (boostTransport t f) :=
  (boost_pullback_conjugate false 3 (-t) f).symm

/-- Both real projections commute with the finite boost flow. -/
-- Review role: BRIDGE | TrivialCharacterProjection.boost_commutes_projectors
theorem boost_commutes_projectors (t : ℝ) (f : Section (Fin 2)) :
    trivialProjector (boostTransport t f) = boostTransport t (trivialProjector f) ∧
      nontrivialProjector (boostTransport t f) = boostTransport t (nontrivialProjector f) := by
  constructor
  · rw [trivialProjector_apply, trivialProjector_apply, ← boost_commutes_galois]
    funext z
    simp [boostTransport, chartPullback, Complex.real_smul]
    ring
  · rw [nontrivialProjector_apply, nontrivialProjector_apply, ← boost_commutes_galois]
    funext z
    simp [boostTransport, chartPullback, Complex.real_smul]
    ring

/-- Algebraic Hamiltonian associated with a real infinitesimal generator.
No unbounded domain or self-adjoint realization is asserted here. -/
-- Review role: SUPPORT | TrivialCharacterProjection.hamiltonianOfRealGenerator
def hamiltonianOfRealGenerator (L : Section n →ₗ[ℝ] Section n) :
    Section n →ₗ[ℝ] Section n := (-Complex.I : ℂ) • L

/-- For `H = -I L`, commutation of `L` with conjugation gives anticommutation
of `H`. Treating the involution as complex-linear would lose this sign. -/
-- Review role: BRIDGE | TrivialCharacterProjection.hamiltonian_anticommutes
theorem hamiltonian_anticommutes (L : Section n →ₗ[ℝ] Section n)
    (hL : ∀ f, galoisInvolution (L f) = L (galoisInvolution f)) (f : Section n) :
    galoisInvolution (hamiltonianOfRealGenerator L f) =
      -hamiltonianOfRealGenerator L (galoisInvolution f) := by
  change galoisInvolution ((-Complex.I : ℂ) • L f) =
    -((-Complex.I : ℂ) • L (galoisInvolution f))
  rw [galois_smul, hL]
  funext z
  simp

/-- The Hamiltonian exchanges the real sectors instead of restricting to them. -/
-- Review role: BRIDGE | TrivialCharacterProjection.hamiltonian_swaps_projectors
theorem hamiltonian_swaps_projectors (L : Section n →ₗ[ℝ] Section n)
    (hL : ∀ f, galoisInvolution (L f) = L (galoisInvolution f)) (f : Section n) :
    hamiltonianOfRealGenerator L (trivialProjector f) =
        nontrivialProjector (hamiltonianOfRealGenerator L f) ∧
      hamiltonianOfRealGenerator L (nontrivialProjector f) =
        trivialProjector (hamiltonianOfRealGenerator L f) := by
  constructor
  · rw [trivialProjector_apply, map_smul, map_add, nontrivialProjector_apply,
      hamiltonian_anticommutes L hL, sub_neg_eq_add]
  · rw [nontrivialProjector_apply, map_smul, map_sub, trivialProjector_apply,
      hamiltonian_anticommutes L hL, ← sub_eq_add_neg]

/-- Conjugation in the spectral chart reverses frequency as well as coefficients.
This is a formula on functions, not a theorem constructing a Mellin transform. -/
-- Review role: SUPPORT | TrivialCharacterProjection.spectralConjugation
def spectralConjugation (ψ : ℝ → ℂ) : ℝ → ℂ := fun t => star (ψ (-t))

/-- A full prescribed phase followed by spectral reversal. -/
-- Review role: SUPPORT | TrivialCharacterProjection.spectralReflection
abbrev spectralReflection := ArithmeticCharacterChannels.phaseReflection

-- Review role: BRIDGE | TrivialCharacterProjection.spectralConjugation_involutive
theorem spectralConjugation_involutive (ψ : ℝ → ℂ) :
    spectralConjugation (spectralConjugation ψ) = ψ := by
  funext t
  simp [spectralConjugation]

/-- The conjugation symmetry is compatible with the full phase. -/
-- Review role: BRIDGE | TrivialCharacterProjection.spectral_reflection_commutes
theorem spectral_reflection_commutes (a ψ : ℝ → ℂ)
    (ha : ∀ t, a (-t) = star (a t)) :
    spectralConjugation (spectralReflection a ψ) =
      spectralReflection a (spectralConjugation ψ) := by
  funext t
  simp [spectralConjugation, spectralReflection, ArithmeticCharacterChannels.phaseReflection, ha]

/-- On a conjugation-fixed input the original multiplier remains in full.
No factor is removed by this real-structure condition. -/
-- Review role: BRIDGE | TrivialCharacterProjection.spectral_fixed_reflection_readout
theorem spectral_fixed_reflection_readout (a ψ : ℝ → ℂ)
    (hψ : spectralConjugation ψ = ψ) (t : ℝ) :
    spectralReflection a ψ t = a t * star (ψ t) := by
  have h := congrFun hψ (-t)
  simp only [spectralConjugation, neg_neg] at h
  exact congrArg (fun x => a t * x) h.symm

/-- Applying the verified degree-three factorization on a conjugation-fixed
input retains both completion coefficients and the full correction factor. -/
-- Review role: BRIDGE | TrivialCharacterProjection.actual_gamma_reflection_on_fixed
theorem actual_gamma_reflection_on_fixed (ψ : ℝ → ℂ)
    (hψ : spectralConjugation ψ = ψ) (t : ℝ) :
    spectralReflection (fun r => ArithmeticGammaFactorization.gammaPhase (3 / 2) (2 * r)) ψ t =
      ArithmeticGammaFactorization.degreeThreeCorrection t *
        (ArithmeticCharacterChannels.evenCompletionCoefficient t *
          ArithmeticCharacterChannels.oddCompletionCoefficient t) * star (ψ t) := by
  rw [spectral_fixed_reflection_readout _ _ hψ t,
    ArithmeticGammaFactorization.degree_three_eq_corrected_gaussian,
    ArithmeticGammaFactorization.reflection_factorization]
  rfl

end Drk.FPL.TrivialCharacterProjection
