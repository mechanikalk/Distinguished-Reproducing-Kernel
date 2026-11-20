import Drk.Papers.NoFreeParameters.SymmetricGeneratorSelection
import Drk.Papers.NoFreeParameters.TraceReturn
import Drk.Papers.DistinguishedReproducingKernel.Analytic

/-!
Connect the one-anchor selector directly to the matrix readout of actual outputs.

Calculated presentation transport first gives covariance of that readout by
uniqueness of limits. Differentiating the resulting equality gives covariance
of its actual derivative. The same readout transports and reproduces a nonzero
frame phase; scalar cancellation gives determinant one, and its derivative at
the identity gives trace zero. The calculated nonzero scalar quadratic then
supplies the remaining algebraic dimension restriction.

There is no identification with a prescribed exponential, abstract operator
algebra, representation map, or separately generated flow. The actual readout's
base value, derivative, scalar quadratic, stage transport and phase identities
remain explicit construction calculations, supplied for the implemented branch
by ActualReproductiveSuppliers. They are not inferred from Realizes alone.
The frame phase remains distinct from the transport determinant.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.SymmetricGeneratorConnections

open Drk.DRK Filter Topology
open scoped Matrix.Norms.Operator

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : IsScalarTower ℝ ℂ ℂ where
  smul_assoc r c v := by
    change ((r : ℂ) * c) * v = (r : ℂ) * (c * v)
    exact mul_assoc (r : ℂ) c v

section Readout

variable {n : ℕ} {Kernel State I : Type*} [Zero Kernel]
    [TopologicalSpace (Kernel × State)]

/-- A calculated matrix identity between allowed presentations of two actual
inputs passes to their realized readouts. Only the readout must be continuous;
neither whole-state covariance nor unitarity of the comparison matrix is assumed. -/
-- Review role: BRIDGE | SymmetricGeneratorConnections.readout_transport_of_presentations
theorem readout_transport_of_presentations
    (A : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    {s t : State} {x y : Kernel × State}
    (hx : P.action s = some x) (hy : P.action t = some y)
    (readout : Kernel × State → Matrix (Fin n) (Fin n) ℂ) (hr : Continuous readout)
    (U : Matrix (Fin n) (Fin n) ℂ) (p : A.presentation t) (q : A.presentation s)
    (hstage : ∀ᶠ j in l, readout (A.value t p j) =
      U * readout (A.value s q j) * U.conjTranspose) :
    readout y = U * readout x * U.conjTranspose := by
  have hp := (hr.tendsto y).comp (((hreal t y).mp hy) p)
  have hq := (hr.tendsto x).comp (((hreal s x).mp hx) q)
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => U * M * U.conjTranspose) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hrot := (hc.tendsto (readout x)).comp hq
  have heq : Tendsto (fun j => readout (A.value t p j)) l
      (𝓝 (U * readout x * U.conjTranspose)) :=
    hrot.congr' (by filter_upwards [hstage] with j hj; exact hj.symm)
  exact tendsto_nhds_unique hp heq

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
    U * readout output * U.conjTranspose = readout output :=
  (readout_transport_of_presentations A l P hreal hout hout readout hr U p q hstage).symm

end Readout

section ActualMatrix

variable {n : ℕ} {Kernel State I : Type*} [Zero Kernel]
    [TopologicalSpace (Kernel × State)]

/-- Differentiate the symmetry of the actual matrix readout after its limit
has been identified. No prescribed exponential or representation map is used;
no derivative of a presentation sequence is interchanged with its limit. -/
-- Review role: BRIDGE | SymmetricGeneratorConnections.generator_covariance_of_actual_limits
theorem generator_covariance_of_actual_limits
    (A : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    (source : ℝ → State) (output : ℝ → Kernel × State)
    (hout : ∀ᶠ t in 𝓝 (0 : ℝ), P.action (source t) = some (output t))
    (readout : Kernel × State → Matrix (Fin n) (Fin n) ℂ) (hr : Continuous readout)
    (Q : Matrix (Fin n) (Fin n) ℂ)
    (hderiv : HasDerivAt (fun t => readout (output t)) Q 0)
    (U : Matrix (Fin n) (Fin n) ℂ)
    (hstage : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ p q : A.presentation (source t),
      ∀ᶠ j in l, readout (A.value (source t) p j) =
        U * readout (A.value (source t) q j) * U.conjTranspose) :
    U * Q * U.conjTranspose = Q := by
  have hfix : ∀ᶠ t in 𝓝 (0 : ℝ),
      U * readout (output t) * U.conjTranspose = readout (output t) := by
    filter_upwards [hout, hstage] with t ht hs
    obtain ⟨p, q, hc⟩ := hs
    exact readout_fixed_of_presentation_transport A l P hreal ht readout hr U p q hc
  exact ((hderiv.const_mul U).mul_const U.conjTranspose).unique
    (hderiv.congr_of_eventuallyEq hfix)

/-- A direct endpoint for a calculated matrix readout of actual outputs. The
readout may compare two actual returns; the discrete return itself need not
start at the identity. No abstract operator algebra, prescribed exponential,
or separate identification with `representedFlow` is required. The derivative,
quadratic and stage laws are calculations to supply from the same construction.
The frame coefficient is cancelled, never identified with the matrix determinant. -/
-- Review role: ALTERNATIVE | SymmetricGeneratorConnections.dimension_eq_two_of_actual_limits
theorem dimension_eq_two_of_actual_limits
    (anchor : Fin n)
    (A : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    (source : ℝ → State) (output : ℝ → Kernel × State)
    (hout : ∀ᶠ t in 𝓝 (0 : ℝ), P.action (source t) = some (output t))
    (readout : Kernel × State → Matrix (Fin n) (Fin n) ℂ)
    (hr : Continuous readout)
    (Q : Matrix (Fin n) (Fin n) ℂ)
    (hzero : readout (output 0) = 1)
    (hderiv : HasDerivAt (fun t => readout (output t)) Q 0)
    (κ : ℂ) (hκ : κ ≠ 0) (hquad : Q * Q = κ • 1)
    (phase : State → ℂ)
    (hne : ∀ᶠ t in 𝓝 (0 : ℝ), phase (source t) ≠ 0)
    (hphaseTransport : ∀ᶠ t in 𝓝 (0 : ℝ),
      phase (output t).2 = (readout (output t)).det * phase (source t))
    (hphaseReturn : ∀ᶠ t in 𝓝 (0 : ℝ), phase (output t).2 = phase (source t))
    (hstage : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (Pi.single anchor (1 : ℂ)) = Pi.single anchor 1 →
      ∀ᶠ t in 𝓝 (0 : ℝ), ∃ p q : A.presentation (source t),
        ∀ᶠ j in l, readout (A.value (source t) p j) =
          U * readout (A.value (source t) q j) * U.conjTranspose) : n = 2 := by
  have hdet : ∀ᶠ t in 𝓝 (0 : ℝ), (readout (output t)).det = 1 := by
    filter_upwards [hne, hphaseTransport, hphaseReturn] with t hn ht hr
    exact mul_right_cancel₀ hn (ht.symm.trans (hr.trans (one_mul _).symm))
  have htrace := TraceReturn.trace_zero_of_determinant_one _ _ hzero hderiv hdet
  apply SymmetricGeneratorSelection.dimension_eq_two_of_covariance anchor Q ?_ κ hκ hquad htrace
  intro U hU hUd hUa
  exact generator_covariance_of_actual_limits A l P hreal source output hout
    readout hr Q hderiv U (hstage U hU hUd hUa)

end ActualMatrix

end Drk.FPL.SymmetricGeneratorConnections
