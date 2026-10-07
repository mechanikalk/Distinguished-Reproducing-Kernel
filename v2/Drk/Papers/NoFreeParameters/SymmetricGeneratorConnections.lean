import Drk.Papers.NoFreeParameters.SymmetricGeneratorSelection
import Drk.Papers.NoFreeParameters.ReturnSupplierBridge
import Drk.Papers.NoFreeParameters.ReturnConstructionConnections
import Drk.Papers.NoFreeParameters.SymmetricCandidateStates

/-!
Connect the one-anchor symmetry selector to the SAME represented generated flow
and the actual outputs of one analytically realized action.

Allowed-presentation matrix readouts determine flow covariance by uniqueness of
limits; differentiation is applied only after that equality. The existing
scalar conclusions calculate the flow's base value, derivative, nonzero
frequency, and quadratic. Exact reproduction of a nonzero carried frame phase,
together with its calculated transport by that same matrix, supplies determinant
one along the flow and hence trace zero. The frame coefficient delta is never
identified with the transport determinant.

The endpoint has no independent covariance, trace, quadratic, skewness,
commutator, full-frame, or transverse-response premise. The actual stage
transport, matrix readout, and phase transport/return calculations remain
explicit construction obligations. Realizes alone does not supply them. The
continuous readout is a represented matrix field, not a spatial derivative
asserted continuous in the topology of pointwise section convergence.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.SymmetricGeneratorConnections

open Drk.DRK Filter Topology ReturnConstructionConnections
open scoped Matrix.Norms.Operator

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : IsScalarTower ℝ ℂ ℂ where
  smul_assoc r c v := by
    change ((r : ℂ) * c) * v = (r : ℂ) * (c * v)
    exact mul_assoc (r : ℂ) c v

section Readout

variable {n : ℕ} {Kernel State I : Type*} [Zero Kernel]
    [TopologicalSpace (Kernel × State)]

/-- The actual operator readout inherits a calculated symmetry of two allowed
presentations of the same input. Neither the action nor its readout is assumed
linear in the whole state. -/
-- Review role: BRIDGE | SymmetricGeneratorConnections.readout_fixed_of_presentation_transport
theorem readout_fixed_of_presentation_transport
    (A : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    {s : State} {output : Kernel × State} (hout : P.action s = some output)
    (readout : Kernel × State → Matrix (Fin n) (Fin n) ℂ) (hr : Continuous readout)
    (U : Matrix (Fin n) (Fin n) ℂ) (p q : A.presentation s)
    (hstage : ∀ᶠ j in l, readout (A.value s p j) =
      U * readout (A.value s q j) * U.conjTranspose) :
    U * readout output * U.conjTranspose = readout output := by
  have hs := (hreal s output).mp hout
  have hp := (hr.tendsto output).comp (hs p)
  have hq := (hr.tendsto output).comp (hs q)
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => U * M * U.conjTranspose) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hrot := (hc.tendsto (readout output)).comp hq
  have heq : Tendsto (fun j => readout (A.value s p j)) l
      (𝓝 (U * readout output * U.conjTranspose)) :=
    hrot.congr' (by filter_upwards [hstage] with j hj; exact hj.symm)
  exact tendsto_nhds_unique heq hp

end Readout

section Represented

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {n : ℕ} {Kernel State I : Type*} [Zero Kernel]
    [TopologicalSpace (Kernel × State)]

local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v
local instance : NormedRing (H →L[ℂ] H) := ContinuousLinearMap.toNormedRing
local instance : NormedAlgebra ℝ (H →L[ℂ] H) := NormedAlgebra.complexToReal
local instance (Q : H →L[ℂ] H) : NormedRing (Algebra.adjoin ℝ {Q}) := Subalgebra.normedRing _
local instance (Q : H →L[ℂ] H) : NormedAlgebra ℝ (Algebra.adjoin ℝ {Q}) :=
  Subalgebra.toNormedAlgebra _
local instance (Q : H →L[ℂ] H) : IsTopologicalRing (Algebra.adjoin ℝ {Q}) :=
  NonUnitalSeminormedRing.toIsTopologicalRing

/-- The existing exponential derivative transfers actual presentation
covariance to the SAME represented generator. No derivative-limit interchange
or independent generator-covariance input is needed. -/
-- Review role: BRIDGE | SymmetricGeneratorConnections.represented_covariance_of_actual_limits
theorem represented_covariance_of_actual_limits
    (A : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b)
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (source : ℝ → State) (output : ℝ → Kernel × State)
    (hout : ∀ᶠ t in 𝓝 (0 : ℝ), P.action (source t) = some (output t))
    (readout : Kernel × State → Matrix (Fin n) (Fin n) ℂ) (hr : Continuous readout)
    (hmatrix : ∀ᶠ t in 𝓝 (0 : ℝ), readout (output t) = representedFlow Q ρ t)
    (U : Matrix (Fin n) (Fin n) ℂ)
    (hstage : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ p q : A.presentation (source t),
      ∀ᶠ j in l, readout (A.value (source t) p j) =
        U * readout (A.value (source t) q j) * U.conjTranspose) :
    U * ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩ * U.conjTranspose =
      ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩ := by
  have hfix : ∀ᶠ t in 𝓝 (0 : ℝ),
      U * representedFlow Q ρ t * U.conjTranspose = representedFlow Q ρ t := by
    filter_upwards [hout, hmatrix, hstage] with t ht hm hs
    obtain ⟨p, q, hc⟩ := hs
    have hfixed := readout_fixed_of_presentation_transport A l P hreal ht readout hr U p q hc
    simpa only [hm] using hfixed
  have hd := representedFlow_hasDerivAt_zero h ρ
  have hrot := (hd.const_mul U).mul_const U.conjTranspose
  exact hrot.unique (hd.congr_of_eventuallyEq hfix)

/-- Supply all three algebraic selection hypotheses from one actual readout
construction: presentation transport supplies covariance, transported phase
reproduction supplies trace zero, and existing scalar conclusions supply the
nonzero quadratic. All calculations use the same represented generated flow.
No raw-kernel determinant multiplier or single-pair formula is requested. -/
-- Review role: ALTERNATIVE | SymmetricGeneratorConnections.dimension_eq_two_of_actual_limits
theorem dimension_eq_two_of_actual_limits [Zero State] {Index : Type*}
    (anchor : Fin n)
    (A : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b)
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (source : ℝ → State) (output : ℝ → Kernel × State)
    (hout : ∀ᶠ t in 𝓝 (0 : ℝ), P.action (source t) = some (output t))
    (matrixReadout : Kernel × State → Matrix (Fin n) (Fin n) ℂ)
    (hr : Continuous matrixReadout)
    (hmatrix : ∀ᶠ t in 𝓝 (0 : ℝ), matrixReadout (output t) = representedFlow Q ρ t)
    (packetReadout : State → SymmetricCandidateStates.Packet n Index)
    (hne : ∀ᶠ t in 𝓝 (0 : ℝ), (packetReadout (source t)).determinantPhase ≠ 0)
    (hphaseTransport : ∀ᶠ t in 𝓝 (0 : ℝ),
      (packetReadout (output t).2).determinantPhase =
        (SymmetricCandidateStates.transport (matrixReadout (output t))
          (packetReadout (source t))).determinantPhase)
    (hphaseReturn : ∀ᶠ t in 𝓝 (0 : ℝ),
      (packetReadout (P.successor (source t))).determinantPhase =
        (packetReadout (source t)).determinantPhase)
    (hstage : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (Pi.single anchor (1 : ℂ)) = Pi.single anchor 1 →
      ∀ᶠ t in 𝓝 (0 : ℝ), ∃ p q : A.presentation (source t),
        ∀ᶠ j in l, matrixReadout (A.value (source t) p j) =
          U * matrixReadout (A.value (source t) q j) * U.conjTranspose) : n = 2 := by
  have hdet : ∀ᶠ t in 𝓝 (0 : ℝ), (representedFlow Q ρ t).det = 1 := by
    filter_upwards [hout, hmatrix, hne, hphaseTransport, hphaseReturn] with
      t ht hm hn htrans hret
    rw [P.successor_of_output ht] at hret
    rw [hm] at htrans
    apply mul_right_cancel₀ hn
    change (representedFlow Q ρ t).det * (packetReadout (source t)).determinantPhase =
      1 * (packetReadout (source t)).determinantPhase
    rw [one_mul]
    exact htrans.symm.trans hret
  have htrace := TraceReturn.trace_zero_of_determinant_one _ _
    (representedFlow_zero Q ρ) (representedFlow_hasDerivAt_zero h ρ) hdet
  have hquad := represented_quadratic_of_scalar_conclusions h ρ
  have hκ : ((-(C7Euler.returnFrequency h ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast neg_ne_zero.mpr (pow_ne_zero 2 (C7Euler.returnFrequency_pos h).ne')
  apply SymmetricGeneratorSelection.dimension_eq_two_of_covariance anchor _ ?_ _ hκ hquad htrace
  intro U hU hUd hUa
  exact represented_covariance_of_actual_limits A l P hreal h ρ source output
    hout matrixReadout hr hmatrix U (hstage U hU hUd hUa)

end Represented
end Drk.FPL.SymmetricGeneratorConnections
