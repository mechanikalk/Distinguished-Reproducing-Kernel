import Drk.Papers.NoFreeParameters.QuaternionicSemilinearObstruction
import Drk.Papers.NoFreeParameters.PresentationContactTransport
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
Descend a full real-linear transport representation through a scalar decoder.
Preservation of decoder fibers, equivalently its kernel, supplies a genuine
representation on the scalar plane. Neither a global character nor a scalar
representation is assumed. A nonzero weight-one orbit supplies surjectivity
of the decoder from two real-independent decoded vectors.

The result applies to the same actual phase readout once its identification
and circle transport are supplied. It does not identify the full spatial
label with that scalar readout, or infer preservation of its fibers from
whole-vector covariance or limit uniqueness.
-/

noncomputable section
namespace Drk.FPL.ScalarDecoderDescent

variable {E G : Type*} [AddCommGroup E] [Module ℝ E] [Monoid G]

/-- A real-linear decoder has invariant fibers exactly when its zero fiber
is preserved by each full transport. -/
-- Review role: BRIDGE | ScalarDecoderDescent.fibers_preserved_iff_kernel
theorem fibers_preserved_iff_kernel (D : E →ₗ[ℝ] ℂ)
    (R : G →* Module.End ℝ E) :
    (∀ g x y, D x = D y → D (R g x) = D (R g y)) ↔
      (∀ g x, D x = 0 → D (R g x) = 0) := by
  constructor
  · intro h g x hx
    simpa using h g x 0 (by simpa using hx)
  · intro h g x y hxy
    have hz : D (x - y) = 0 := by simp [hxy]
    have ht := h g (x - y) hz
    simpa only [map_sub, sub_eq_zero] using ht

/-- A calculation on transported presentation values can supply decoder
fiber preservation. Equality of the ORIGINAL scalar readouts is the only
input to the stage comparison; this is stronger than full-vector covariance.
The spatial decoder need not be differentiated through any limit. -/
-- Review role: BRIDGE | ScalarDecoderDescent.fibers_preserved_of_realized_stages
theorem fibers_preserved_of_realized_stages
    {Kernel S I : Type*} [Zero Kernel] [TopologicalSpace (Kernel × S)]
    (A : DRK.Analytic.Presentations S (Kernel × S) I)
    (l : Filter I) [Filter.NeBot l] (P : DRK.ClosureProposal Kernel S)
    (hreal : DRK.Analytic.Realizes A l P)
    (source : E → S) (output : E → Kernel × S)
    (hout : ∀ x, P.action (source x) = some (output x))
    (readout : Kernel × S → ℂ) (hcontinuous : Continuous readout)
    (D : E →ₗ[ℝ] ℂ) (hreadout : ∀ x, readout (output x) = D x)
    (R : G →* Module.End ℝ E)
    (hstage : ∀ g x y, D x = D y →
      ∃ p : A.presentation (source (R g x)),
      ∃ q : A.presentation (source (R g y)),
      ∀ᶠ j in l, readout (A.value (source (R g x)) p j) =
        readout (A.value (source (R g y)) q j)) :
    ∀ g x y, D x = D y → D (R g x) = D (R g y) := by
  intro g x y hxy
  obtain ⟨p, q, hpq⟩ := hstage g x y hxy
  have hp := (hcontinuous.tendsto _).comp ((hreal _ _).mp (hout (R g x)) p)
  have hq := (hcontinuous.tendsto _).comp ((hreal _ _).mp (hout (R g y)) q)
  rw [hreadout] at hp hq
  exact tendsto_nhds_unique (hp.congr' hpq) hq

/-- Full representation laws descend to the scalar readout once its kernel
is invariant and it covers the scalar plane. A right inverse is auxiliary;
the resulting action is determined by all decoded vectors. -/
-- Review role: MAIN | ScalarDecoderDescent.exists_scalar_representation
theorem exists_scalar_representation (D : E →ₗ[ℝ] ℂ)
    (hD : Function.Surjective D) (R : G →* Module.End ℝ E)
    (hker : ∀ g x, D x = 0 → D (R g x) = 0) :
    ∃ rho : G →* Module.End ℝ ℂ, ∀ g x, rho g (D x) = D (R g x) := by
  obtain ⟨S, hS⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hD)
  have hs (z : ℂ) : D (S z) = z := LinearMap.congr_fun hS z
  let action (g : G) : Module.End ℝ ℂ := D.comp ((R g).comp S)
  have factor (g : G) (x : E) : action g (D x) = D (R g x) := by
    have hz : D (x - S (D x)) = 0 := by simp [hs]
    have ht := hker g (x - S (D x)) hz
    have he : D (R g x) = D (R g (S (D x))) := by
      simpa only [map_sub, sub_eq_zero] using ht
    exact he.symm
  refine ⟨{ toFun := action, map_one' := ?_, map_mul' := ?_ }, factor⟩
  · ext z
    obtain ⟨x, rfl⟩ := hD z
    rw [factor, map_one]
    rfl
  · intro g h
    ext z
    obtain ⟨x, rfl⟩ := hD z
    change action (g * h) (D x) = action g (action h (D x))
    rw [factor, factor, factor, map_mul]
    rfl

/-- Coverage makes the descended scalar representation unique, independently
of the right inverse used to construct it. -/
-- Review role: BRIDGE | ScalarDecoderDescent.scalar_representation_unique
theorem scalar_representation_unique (D : E →ₗ[ℝ] ℂ)
    (hD : Function.Surjective D) (R : G →* Module.End ℝ E)
    (rho sigma : G →* Module.End ℝ ℂ)
    (hrho : ∀ g x, rho g (D x) = D (R g x))
    (hsigma : ∀ g x, sigma g (D x) = D (R g x)) : rho = sigma := by
  ext g z
  obtain ⟨x, rfl⟩ := hD z
  rw [hrho, hsigma]

/-- One nonzero decoded vector and its quarter-phase image already span
the scalar plane over R. This derives coverage without a new rank premise. -/
-- Review role: BRIDGE | ScalarDecoderDescent.surjective_of_quarter_phase
theorem surjective_of_quarter_phase (D : E →ₗ[ℝ] ℂ) (x y : E)
    (hne : D x ≠ 0) (hy : D y = Complex.I * D x) : Function.Surjective D := by
  intro z
  refine ⟨(z / D x).re • x + (z / D x).im • y, ?_⟩
  rw [map_add, map_smul, map_smul, hy]
  calc
    (z / D x).re • D x + (z / D x).im • (Complex.I * D x) =
        ((z / D x).re + (z / D x).im * Complex.I) * D x := by
      simp only [Complex.real_smul]
      ring
    _ = z := by rw [Complex.re_add_im, div_mul_cancel₀ z hne]

open QuaternionicPhaseCharacter QuaternionicPhaseEmbedding
open QuaternionicSemilinearObstruction

/-- A full quaternionic vector action can have a nonzero circle orbit, but
that orbit's scalar decoder cannot have invariant fibers. The forbidden
scalar representation and its surjectivity are both derived here. -/
-- Review role: MAIN | ScalarDecoderDescent.no_quaternionic_decoder_descent
theorem no_quaternionic_decoder_descent (D : E →ₗ[ℝ] ℂ)
    (R : PhaseGroup →* Module.End ℝ E) (x : E) (hne : D x ≠ 0)
    (hcircle : ∀ zeta : unitary ℂ,
      D (R (circleEmbedding zeta) x) = (zeta : ℂ) * D x)
    (hker : ∀ g v, D v = 0 → D (R g v) = 0) : False := by
  have hquarter : D (R iPhase x) = Complex.I * D x := by
    simpa only [circleEmbedding_i, iCircle_coe] using hcircle iCircle
  have hD := surjective_of_quarter_phase D x (R iPhase x) hne hquarter
  obtain ⟨rho, hfactor⟩ := exists_scalar_representation D hD R hker
  apply no_real_representation_on_phase_orbit rho hne
  intro zeta
  rw [hfactor]
  exact hcircle zeta

/-- The quaternionic obstruction can be entered directly from evaluated
scalar-fiber identities. These identities are the construction calculation;
they are not inferred merely from reversible presentation reindexing. -/
-- Review role: MAIN | ScalarDecoderDescent.no_quaternionic_descent_of_realized_stages
theorem no_quaternionic_descent_of_realized_stages
    {Kernel S I : Type*} [Zero Kernel] [TopologicalSpace (Kernel × S)]
    (A : DRK.Analytic.Presentations S (Kernel × S) I)
    (l : Filter I) [Filter.NeBot l] (P : DRK.ClosureProposal Kernel S)
    (hreal : DRK.Analytic.Realizes A l P)
    (source : E → S) (output : E → Kernel × S)
    (hout : ∀ x, P.action (source x) = some (output x))
    (readout : Kernel × S → ℂ) (hcontinuous : Continuous readout)
    (D : E →ₗ[ℝ] ℂ) (hreadout : ∀ x, readout (output x) = D x)
    (R : PhaseGroup →* Module.End ℝ E)
    (hstage : ∀ g x y, D x = D y →
      ∃ p : A.presentation (source (R g x)),
      ∃ q : A.presentation (source (R g y)),
      ∀ᶠ j in l, readout (A.value (source (R g x)) p j) =
        readout (A.value (source (R g y)) q j))
    (x : E) (hne : D x ≠ 0)
    (hcircle : ∀ zeta : unitary ℂ,
      D (R (circleEmbedding zeta) x) = (zeta : ℂ) * D x) : False := by
  apply no_quaternionic_decoder_descent D R x hne hcircle
  exact (fibers_preserved_iff_kernel D R).mp
    (fibers_preserved_of_realized_stages A l P hreal source output hout
      readout hcontinuous D hreadout R hstage)

open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
open ProducedPhaseCharacter QuaternionicProducedPhaseConnection

/-- On the actual embedded source orbit, the calculated phase weight
supplies the scalar circle law. Only preservation of this SAME decoder's
fibers remains as the descent requirement on the full vector action. -/
-- Review role: MAIN | ScalarDecoderDescent.no_actual_decoder_descent
theorem no_actual_decoder_descent
    {compact : Bool} {Index : Type*}
    (D : E →ₗ[ℝ] ℂ) (R : PhaseGroup →* Module.End ℝ E)
    (embed : State compact Index → E)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hread : ∀ t, GluedAdmitted compact Index t → D (embed t) = decodedPhase t)
    (hinput : ∀ zeta : unitary ℂ,
      R (circleEmbedding zeta) (embed s) =
        embed (transportState compact Index (ActualPhaseCharacter.axisEmbedding zeta) s))
    (hker : ∀ g v, D v = 0 → D (R g v) = 0) : False := by
  apply no_quaternionic_decoder_descent D R (embed s)
  · rw [hread s hs]
    exact decodedPhase_nonzero hs
  · intro zeta
    rw [hinput, hread _ (transportState_admitted compact Index _
      (ActualPhaseCharacter.axisEmbedding zeta).property.1 hs),
      decoded_axis_weight zeta hs, hread s hs]
  · exact hker

end Drk.FPL.ScalarDecoderDescent
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
