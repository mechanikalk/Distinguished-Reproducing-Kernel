import Drk.Papers.NoFreeParameters.CayleyPairReturn
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Full kernel-jet observability and the extra response-factorization obligation.

The actual chart jet is faithful. A direction in the kernel of the pair
generator is nevertheless fixed, not killed, by the Cayley successor and its
section pullback. This is compatible with an injective successor derivative.

Completeness of a supplied response follows if the FULL jet factors through
that same response. That factorization is an explicit additional premise; it
is not derived from scalar reproduction or kernel-preserving transport. No
admission predicate or identification of a generator with a successor
derivative is introduced here.
-/

noncomputable section
namespace Drk.FPL.KernelResponseObservability

open KernelJetCarrier KernelSectionTransport CayleyPairReturn PolynomialReturnAudit

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ

local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Every nonzero direction is visible in the full differentiated chart kernel. -/
-- Review role: BRIDGE | KernelResponseObservability.jet_ne_zero
theorem jet_ne_zero (p : ℕ) (hp : p ≠ 0) {v : n → ℂ} (hv : v ≠ 0) :
    jet p v ≠ 0 := by
  intro h
  apply hv
  apply jetMap_injective p hp
  change jet p v = jet p 0
  exact h.trans (map_zero (jetMap (n := n) p)).symm

/-- A generator-kernel direction is fixed by the actual Cayley polynomial. -/
-- Review role: BRIDGE | KernelResponseObservability.cayley_spectator_fixed
theorem cayley_spectator_fixed (Q : Matrix n n ℂ) (t : ℝ) (v : n → ℂ)
    (hv : Q.mulVec v = 0) : (cayleyReturn Q t).mulVec v = v := by
  have hs : (Q * Q).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  simp [cayleyReturn, polynomialReturn, Matrix.add_mulVec, Matrix.smul_mulVec,
    hs, hv]

/-- The whole scalar curve in a spectator direction survives the same return. -/
-- Review role: BRIDGE | KernelResponseObservability.cayley_spectator_curve_fixed
theorem cayley_spectator_curve_fixed (Q : Matrix n n ℂ) (t : ℝ) (v : n → ℂ)
    (hv : Q.mulVec v = 0) (s : ℝ) :
    (cayleyReturn Q t).mulVec (s • v) = s • v := by
  rw [Matrix.mulVec_smul, cayley_spectator_fixed Q t v hv]

/-- A fixed spectator remains fixed through every iterate, without being invisible. -/
-- Review role: BRIDGE | KernelResponseObservability.cayley_spectator_iterate_fixed
theorem cayley_spectator_iterate_fixed (Q : Matrix n n ℂ) (t : ℝ) (v : n → ℂ)
    (hv : Q.mulVec v = 0) (k : ℕ) :
    ((cayleyReturn Q t).mulVec^[k]) v = v :=
  Function.iterate_fixed (cayley_spectator_fixed Q t v hv) k

/-- Actual kernel sections along the spectator curve are transported unchanged. -/
-- Review role: BRIDGE | KernelResponseObservability.cayley_spectator_section_fixed
theorem cayley_spectator_section_fixed (compact : Bool) (p : ℕ)
    (Q : Matrix n n ℂ) (t : ℝ) (v : n → ℂ) (hv : Q.mulVec v = 0) (s : ℝ) :
    pullback (cayleyReturn Q t) (kernelSection compact p (s • v)) =
      kernelSection compact p (s • v) := by
  rw [pullback_section, cayley_spectator_curve_fixed Q t v hv s]

/-- The first kernel jet of the same spectator is preserved, not annihilated. -/
-- Review role: BRIDGE | KernelResponseObservability.cayley_spectator_jet_fixed
theorem cayley_spectator_jet_fixed (p : ℕ) (Q : Matrix n n ℂ) (t : ℝ)
    (v : n → ℂ) (hv : Q.mulVec v = 0) :
    pullback (cayleyReturn Q t) (jet p v) = jet p v := by
  rw [pullback_jet, cayley_spectator_fixed Q t v hv]

/-- Differentiating the unchanged family still detects its nonzero displacement. -/
-- Review role: BRIDGE | KernelResponseObservability.spectator_curve_observable
theorem spectator_curve_observable (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (Q : Matrix n n ℂ) (t : ℝ) (v : n → ℂ) (hQv : Q.mulVec v = 0) (hv : v ≠ 0) :
    jet p v ≠ 0 ∧
      pullback (cayleyReturn Q t) (jet p v) = jet p v ∧
      ∀ z, HasDerivAt (fun s : ℝ => kernel compact p z (s • v)) (jet p v z) 0 :=
  ⟨jet_ne_zero p hp hv, cayley_spectator_jet_fixed p Q t v hQv,
    fun z => kernel_first_derivative compact p z v⟩

omit [DecidableEq n] in
/-- A supplied response is complete if the full faithful jet is decoded from it.
The factorization is the exact additional obligation, not a reproduction theorem. -/
-- Review role: ALTERNATIVE | KernelResponseObservability.response_injective_of_jet_factorization
theorem response_injective_of_jet_factorization {Y : Type*} (p : ℕ) (hp : p ≠ 0)
    (response : (n → ℂ) → Y) (decode : Y → ((n → ℂ) → ℂ))
    (hfactor : ∀ v, jet p v = decode (response v)) : Function.Injective response := by
  intro v w h
  apply jetMap_injective p hp
  change jet p v = jet p w
  rw [hfactor, hfactor, h]

/-- The same conditional bridge applies to full jets after an actual unitary return. -/
-- Review role: ALTERNATIVE | KernelResponseObservability.response_injective_of_transported_jet_factorization
theorem response_injective_of_transported_jet_factorization {Y : Type*}
    (p : ℕ) (hp : p ≠ 0) (U : Matrix n n ℂ) (hU : U.conjTranspose * U = 1)
    (response : (n → ℂ) → Y) (decode : Y → ((n → ℂ) → ℂ))
    (hfactor : ∀ v, pullback U (jet p v) = decode (response v)) :
    Function.Injective response := by
  intro v w h
  have hj : jet p (U.mulVec v) = jet p (U.mulVec w) := by
    simpa only [pullback_jet] using (hfactor v).trans ((congrArg decode h).trans (hfactor w).symm)
  have he : U.mulVec v = U.mulVec w := jetMap_injective p hp hj
  have hi := congrArg U.conjTranspose.mulVec he
  simpa only [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] using hi

omit [DecidableEq n] in
/-- Two complex scalar responses can encode all first jets only in dimension at most two.
Complex linearity of the response and the full-jet factorization remain explicit. -/
-- Review role: ALTERNATIVE | KernelResponseObservability.dimension_le_two_of_response_factorization
theorem dimension_le_two_of_response_factorization (p : ℕ) (hp : p ≠ 0)
    (response : (n → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    (decode : (Fin 2 → ℂ) → ((n → ℂ) → ℂ))
    (hfactor : ∀ v, jet p v = decode (response v)) : Fintype.card n ≤ 2 := by
  have hi := response_injective_of_jet_factorization p hp response decode hfactor
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  simpa using hd

omit [DecidableEq n] in
/-- A nonzero direction lost by a partial response obstructs the full-jet decoder. -/
-- Review role: DIAGNOSTIC | KernelResponseObservability.no_factorization_of_invisible_nonzero_direction
theorem no_factorization_of_invisible_nonzero_direction {Y : Type*}
    (p : ℕ) (hp : p ≠ 0) (response : (n → ℂ) → Y)
    (v : n → ℂ) (hv : v ≠ 0) (hresponse : response v = response 0) :
    ¬ ∃ decode : Y → ((n → ℂ) → ℂ), ∀ w, jet p w = decode (response w) := by
  rintro ⟨decode, hfactor⟩
  exact hv (response_injective_of_jet_factorization p hp response decode hfactor hresponse)

end Drk.FPL.KernelResponseObservability
