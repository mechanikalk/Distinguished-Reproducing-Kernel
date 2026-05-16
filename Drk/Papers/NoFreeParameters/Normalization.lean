import Drk.Papers.NoFreeParameters.Basic

/-!
# No Free Parameters: Unified Normalization

This file formalizes the first pass at Theorem 8.1.  The heavy scalar analysis
is still supplied as an input to the theorem ladder, but the output is no longer
an opaque proposition: it records the exact fixed-point law, the scalar-only
obstruction, and a universal channel selection.
-/

namespace Drk
namespace NoFreeParameters

universe u v

variable {P : ReproductionProblem}

/-- A residual scalar closure is the forbidden projective fixed-point equation:
the closure operator reproduces the kernel only after multiplication by a
nontrivial scalar. -/
def ResidualScalarClosure (P : ReproductionProblem) : Prop :=
  ∃ c : Complex, c ≠ 1 ∧ P.Closure P.Kernel = fun z w => c * P.Kernel z w

/-- Data witnessing a residual scalar closure with a named scalar. -/
structure ResidualScalarClosureData (P : ReproductionProblem) where
  scalar : Complex
  scalar_ne_one : scalar ≠ 1
  closure_eq : P.Closure P.Kernel = fun z w => scalar * P.Kernel z w

namespace ResidualScalarClosureData

variable {P : ReproductionProblem}

/-- Forget named residual scalar data to the existential closure predicate. -/
theorem toResidualScalarClosure (D : ResidualScalarClosureData P) :
    ResidualScalarClosure P :=
  ⟨D.scalar, D.scalar_ne_one, D.closure_eq⟩

end ResidualScalarClosureData

/-- If `c` is nonzero, then `1 + c` is a nontrivial scalar. -/
theorem one_add_ne_one_of_ne_zero {c : Complex} (hc : c ≠ 0) :
    1 + c ≠ 1 := by
  intro h
  have hzero : c = 0 := by
    have hsub := congrArg (fun x : Complex => x - 1) h
    simpa using hsub
  exact hc hzero

/-- Theorem 7.1: a residual nontrivial scalar closure is precisely a
projective closure obstruction. -/
theorem residual_scalar_obstruction
    (h : ResidualScalarClosure P) : ProjectivelyClosed P :=
  h

/-- Theorem 7.1, data-carrying form. -/
theorem residual_scalar_obstruction_of_data
    (h : ResidualScalarClosureData P) : ProjectivelyClosed P :=
  residual_scalar_obstruction h.toResidualScalarClosure

/-- Corollary 7.2: exact non-projective reproduction excludes residual scalar
freedom. -/
theorem exactness_exclusion
    (h : NonProjectiveExact P) : ¬ ResidualScalarClosure P := by
  intro hResidual
  exact h.2 (residual_scalar_obstruction hResidual)

/-- A convenience form of Corollary 7.2 when the primitive exact law and
projective exclusion have already been split apart. -/
theorem exactness_exclusion_of_not_projectivelyClosed
    (h : ¬ ProjectivelyClosed P) : ¬ ResidualScalarClosure P := by
  intro hResidual
  exact h (residual_scalar_obstruction hResidual)

/-- Data carried by unified exact normalization.

The selected channel is universal: every reproduction channel agrees with it.
This is the reusable output consumed by the reproduction-channel uniqueness
step.
-/
structure UnifiedExactNormalizationData (P : ReproductionProblem) where
  nonProjectiveExact : NonProjectiveExact P
  scalarOnly : ScalarOnlyObstruction.{u, v} P
  selection : ChannelSelection P

namespace UnifiedExactNormalizationData

variable {P : ReproductionProblem} (D : UnifiedExactNormalizationData.{u, v} P)

include D

/-- Unified normalization data contains the primitive exact fixed-point law. -/
theorem exactFixedPoint : ExactFixedPoint P :=
  D.nonProjectiveExact.1

/-- Unified normalization data retains the selected exact closed-state
witness supplied by non-projective exactness. -/
noncomputable def exactClosedState : ExactClosedState P :=
  D.nonProjectiveExact.data

/-- Unified normalization data preserves the maintained kernel component. -/
theorem closure_kernel_component_eq :
    P.Closure P.Kernel = P.Kernel :=
  D.nonProjectiveExact.closure_kernel_component_eq

/-- The selected exact closed-state witness has the primitive state-transform
form `T_K(Σ) = (K, Σ')`. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState :
    D.exactClosedState.stateClosure D.exactClosedState.inputState =
      (P.Kernel, D.exactClosedState.closedState) :=
  D.nonProjectiveExact.data_stateClosure_inputState_eq_kernel_closedState

/-- The selected exact closed-state witness has primitive state-transform
output `(K, Σ')` and strict maintained-kernel containment. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate :
    D.exactClosedState.stateClosure D.exactClosedState.inputState =
        (P.Kernel, D.exactClosedState.closedState) ∧
      D.exactClosedState.kernelSubstate ⊂ D.exactClosedState.closedState :=
  D.nonProjectiveExact.data_stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate

/-- The selected exact closed-state witness has pair output `(K, Σ')`. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState :
    D.exactClosedState.closureOutput =
      (P.Kernel, D.exactClosedState.closedState) :=
  D.nonProjectiveExact.data_closureOutput_eq_kernel_closedState

/-- The selected exact closed-state witness keeps the maintained kernel as a
proper substate of the closed state. -/
theorem exactClosedState_kernelSubstate_ssubset_closedState :
    D.exactClosedState.kernelSubstate ⊂ D.exactClosedState.closedState :=
  D.nonProjectiveExact.data_kernelSubstate_ssubset_closedState

/-- The selected exact closed-state witness does not identify the maintained
kernel with the whole closed state. -/
theorem exactClosedState_kernelSubstate_ne_closedState :
    D.exactClosedState.kernelSubstate ≠ D.exactClosedState.closedState :=
  D.nonProjectiveExact.data_kernelSubstate_ne_closedState

/-- The selected exact closed-state witness contains content outside the
maintained-kernel substate. -/
theorem exactClosedState_has_extra_state :
    ∃ x : D.exactClosedState.State,
      x ∈ D.exactClosedState.closedState ∧
        x ∉ D.exactClosedState.kernelSubstate :=
  D.nonProjectiveExact.data_has_extra_state

/-- The selected exact closed-state witness has primitive state-transform
output `(K, Σ')` and a concrete extra closed-state element. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState_and_has_extra_state :
    D.exactClosedState.stateClosure D.exactClosedState.inputState =
        (P.Kernel, D.exactClosedState.closedState) ∧
      ∃ x : D.exactClosedState.State,
        x ∈ D.exactClosedState.closedState ∧
          x ∉ D.exactClosedState.kernelSubstate :=
  D.nonProjectiveExact.data_stateClosure_inputState_eq_kernel_closedState_and_has_extra_state

/-- The selected exact closed-state witness simultaneously has pair output
`(K, Σ')` and strict maintained-kernel containment. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState_and_kernelProperSubstate :
    D.exactClosedState.closureOutput =
        (P.Kernel, D.exactClosedState.closedState) ∧
      D.exactClosedState.kernelSubstate ⊂ D.exactClosedState.closedState :=
  D.nonProjectiveExact.data_closureOutput_eq_kernel_closedState_and_kernelProperSubstate

/-- The selected exact closed-state witness simultaneously has pair output
`(K, Σ')` and a concrete extra closed-state element. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState_and_has_extra_state :
    D.exactClosedState.closureOutput =
        (P.Kernel, D.exactClosedState.closedState) ∧
      ∃ x : D.exactClosedState.State,
        x ∈ D.exactClosedState.closedState ∧
          x ∉ D.exactClosedState.kernelSubstate :=
  D.nonProjectiveExact.data_closureOutput_eq_kernel_closedState_and_has_extra_state

/-- Unified normalization data has the primitive state-transform form
`T_K(Σ) = (K, Σ')`. -/
theorem stateClosure_inputState_eq_kernel_closedState :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) :=
  D.nonProjectiveExact.stateClosure_inputState_eq_kernel_closedState

/-- Unified normalization data keeps the primitive state-transform output and
strict state containment on the same closed-state witness. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
        S.kernelSubstate ⊂ S.closedState :=
  D.nonProjectiveExact.stateClosure_inputState_eq_kernel_closedState_and_kernel_properSubstate

/-- Unified normalization data carries the full exact-closure pair output
`(K, Σ')`. -/
theorem closureOutput_eq_kernel_closedState :
    ∃ S : ExactClosedState P, S.closureOutput = (P.Kernel, S.closedState) :=
  D.nonProjectiveExact.closure_output_eq_kernel_closedState

/-- Unified normalization data starts from an input state containing the
maintained-kernel part. -/
theorem kernelMemInputState :
    ∃ S : ExactClosedState P, S.kernelPart ∈ S.inputState :=
  D.nonProjectiveExact.kernel_mem_inputState

/-- Unified normalization data keeps the maintained kernel as a proper substate
of the closed state. -/
theorem kernelProperSubstate :
    ∃ S : ExactClosedState P, S.kernelSubstate ⊂ S.closedState :=
  D.nonProjectiveExact.kernel_properSubstate

/-- Unified normalization data keeps the exact pair output and strict state
containment on the same closed-state witness. -/
theorem closureOutput_eq_kernel_closedState_and_kernelProperSubstate :
    ∃ S : ExactClosedState P,
      S.closureOutput = (P.Kernel, S.closedState) ∧
        S.kernelSubstate ⊂ S.closedState :=
  D.nonProjectiveExact.closure_output_eq_kernel_closedState_and_kernel_properSubstate

/-- Unified normalization data does not identify the maintained kernel with the
whole closed state. -/
theorem kernelDoesNotExhaustClosedState :
    ∃ S : ExactClosedState P, S.kernelSubstate ≠ S.closedState :=
  D.nonProjectiveExact.kernel_does_not_exhaust_closedState

/-- Unified normalization data contains a concrete closed-state witness outside
the maintained-kernel substate. -/
theorem closedStateHasExtraState :
    ∃ S : ExactClosedState P,
      ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  D.nonProjectiveExact.closedState_has_extra_state

/-- Unified normalization data keeps the primitive state-transform output and
a concrete extra closed-state witness on the same closed state. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_closedStateHasExtraState :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
        ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  D.nonProjectiveExact.stateClosure_inputState_eq_kernel_closedState_and_closedState_has_extra_state

/-- Unified normalization data keeps the exact pair output and a concrete
extra closed-state witness on the same closed state. -/
theorem closureOutput_eq_kernel_closedState_and_closedStateHasExtraState :
    ∃ S : ExactClosedState P,
      S.closureOutput = (P.Kernel, S.closedState) ∧
        ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  D.nonProjectiveExact.closure_output_eq_kernel_closedState_and_closedState_has_extra_state

/-- Unified normalization data rules out nontrivial projective closure. -/
theorem not_projectivelyClosed : ¬ ProjectivelyClosed P :=
  D.nonProjectiveExact.2

/-- Unified normalization data excludes any residual scalar closure. -/
theorem rejectsResidualScalarClosure : ¬ ResidualScalarClosure P :=
  exactness_exclusion D.nonProjectiveExact

/-- Data-carrying residual scalar closures are also excluded. -/
theorem rejectsResidualScalarClosureData
    (R : ResidualScalarClosureData P) : False :=
  D.rejectsResidualScalarClosure R.toResidualScalarClosure

/-- Unified normalization data retains the scalar-only obstruction that forced
the normalization collapse. -/
theorem scalarOnlyObstruction : ScalarOnlyObstruction.{u, v} P :=
  D.scalarOnly

/-- Unified normalization data says every boundary/contact residue is scalar. -/
theorem boundaryResidue_scalar
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    R.IsScalar :=
  D.scalarOnlyObstruction.boundaryResidue_scalar R

/-- Unified normalization data rules out non-radial boundary/contact residue
witnesses. -/
theorem noNonRadialBoundaryResidue
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    ¬ R.HasNonRadialWitness :=
  D.scalarOnlyObstruction.noNonRadialBoundaryResidue R

/-- Unified normalization data forces boundary deformation factors to be
constant once boundary factorization data is available. -/
theorem deformationConstant_of_factorization
    (F : BoundaryScalarObstruction.BoundaryFactorizationData.{u, v} P) :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P :=
  D.scalarOnlyObstruction.deformationConstant_of_factorization F

/-- Unified normalization data rejects holomorphic nonconstant boundary
deformations once boundary factorization data is available. -/
theorem rejectsHolomorphicNonconstantDeformation
    (F : BoundaryScalarObstruction.BoundaryFactorizationData.{u, v} P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  D.scalarOnlyObstruction.rejectsHolomorphicNonconstantDeformation F H

/-- The stored selected channel is a witness of reproduction-channel uniqueness. -/
theorem channelSelectionNonempty : Nonempty (ChannelSelection P) :=
  ⟨D.selection⟩

/-- Unified normalization data projects directly to reproduction-channel
uniqueness. -/
theorem toReproductionChannelUnique : ReproductionChannelUnique P :=
  D.selection.toReproductionChannelUnique

/-- Unified normalization data projects directly to the FPL single-channel
normalization proposition. -/
theorem toSingleNormalizationChannel : SingleNormalizationChannel P :=
  D.selection.toSingleNormalizationChannel

/-- The concrete selected channel stored by unified normalization data. -/
def selectedChannel : ReproductionChannel P :=
  D.selection.channel

/-- Every reproduction channel agrees with the selected channel. -/
theorem allChannels_eq_selected (channel : ReproductionChannel P) :
    channel = D.selectedChannel :=
  D.selection.all_channels_eq channel

/-- The selected channel closes exactly back to the problem kernel. -/
theorem selectedChannel_exact :
    P.Closure D.selectedChannel.normalizedKernel = P.Kernel :=
  D.selectedChannel.exact

/-- Unified normalization data implies reproduction-channel uniqueness. -/
theorem channelUnique : ReproductionChannelUnique P :=
  D.toReproductionChannelUnique

end UnifiedExactNormalizationData

/-- Theorem 8.1 output: exact normalization has been unified into a single
universal reproduction channel. -/
def UnifiedExactNormalization (P : ReproductionProblem) : Prop :=
  Nonempty (UnifiedExactNormalizationData.{u, v} P)

namespace UnifiedExactNormalizationData

variable {P : ReproductionProblem}

/-- Concrete unified-normalization data supplies the paper-facing theorem 8.1
package. -/
theorem toUnifiedExactNormalization
    (D : UnifiedExactNormalizationData.{u, v} P) :
    UnifiedExactNormalization.{u, v} P :=
  ⟨D⟩

end UnifiedExactNormalizationData

namespace UnifiedExactNormalization

/-- Extract data from unified exact normalization. -/
noncomputable def data
    (h : UnifiedExactNormalization.{u, v} P) :
    UnifiedExactNormalizationData.{u, v} P :=
  Classical.choice h

/-- Unified exact normalization contains the primitive exact fixed-point law. -/
theorem exactFixedPoint (h : UnifiedExactNormalization.{u, v} P) :
    ExactFixedPoint P := by
  rcases h with ⟨hUnified⟩
  exact hUnified.exactFixedPoint

/-- Unified exact normalization retains the selected exact closed-state
witness from its data package. -/
noncomputable def exactClosedState
    (h : UnifiedExactNormalization.{u, v} P) : ExactClosedState P :=
  h.data.exactClosedState

/-- Unified exact normalization preserves the maintained kernel component. -/
theorem closure_kernel_component_eq
    (h : UnifiedExactNormalization.{u, v} P) :
    P.Closure P.Kernel = P.Kernel := by
  rcases h with ⟨hUnified⟩
  exact hUnified.closure_kernel_component_eq

/-- The selected exact closed-state witness has the primitive state-transform
form `T_K(Σ) = (K, Σ')`. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState
    (h : UnifiedExactNormalization.{u, v} P) :
    h.exactClosedState.stateClosure h.exactClosedState.inputState =
      (P.Kernel, h.exactClosedState.closedState) :=
  h.data.exactClosedState_stateClosure_inputState_eq_kernel_closedState

/-- The selected exact closed-state witness has primitive state-transform
output `(K, Σ')` and strict maintained-kernel containment. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate
    (h : UnifiedExactNormalization.{u, v} P) :
    h.exactClosedState.stateClosure h.exactClosedState.inputState =
        (P.Kernel, h.exactClosedState.closedState) ∧
      h.exactClosedState.kernelSubstate ⊂ h.exactClosedState.closedState :=
  h.data.exactClosedState_stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate

/-- The selected exact closed-state witness has pair output `(K, Σ')`. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState
    (h : UnifiedExactNormalization.{u, v} P) :
    h.exactClosedState.closureOutput =
      (P.Kernel, h.exactClosedState.closedState) :=
  h.data.exactClosedState_closureOutput_eq_kernel_closedState

/-- The selected exact closed-state witness keeps the maintained kernel as a
proper substate of the closed state. -/
theorem exactClosedState_kernelSubstate_ssubset_closedState
    (h : UnifiedExactNormalization.{u, v} P) :
    h.exactClosedState.kernelSubstate ⊂ h.exactClosedState.closedState :=
  h.data.exactClosedState_kernelSubstate_ssubset_closedState

/-- The selected exact closed-state witness does not identify the maintained
kernel with the whole closed state. -/
theorem exactClosedState_kernelSubstate_ne_closedState
    (h : UnifiedExactNormalization.{u, v} P) :
    h.exactClosedState.kernelSubstate ≠ h.exactClosedState.closedState :=
  h.data.exactClosedState_kernelSubstate_ne_closedState

/-- The selected exact closed-state witness contains content outside the
maintained-kernel substate. -/
theorem exactClosedState_has_extra_state
    (h : UnifiedExactNormalization.{u, v} P) :
    ∃ x : h.exactClosedState.State,
      x ∈ h.exactClosedState.closedState ∧
        x ∉ h.exactClosedState.kernelSubstate :=
  h.data.exactClosedState_has_extra_state

/-- The selected exact closed-state witness has primitive state-transform
output `(K, Σ')` and a concrete extra closed-state element. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState_and_has_extra_state
    (h : UnifiedExactNormalization.{u, v} P) :
    h.exactClosedState.stateClosure h.exactClosedState.inputState =
        (P.Kernel, h.exactClosedState.closedState) ∧
      ∃ x : h.exactClosedState.State,
        x ∈ h.exactClosedState.closedState ∧
          x ∉ h.exactClosedState.kernelSubstate :=
  h.data.exactClosedState_stateClosure_inputState_eq_kernel_closedState_and_has_extra_state

/-- The selected exact closed-state witness simultaneously has pair output
`(K, Σ')` and strict maintained-kernel containment. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState_and_kernelProperSubstate
    (h : UnifiedExactNormalization.{u, v} P) :
    h.exactClosedState.closureOutput =
        (P.Kernel, h.exactClosedState.closedState) ∧
      h.exactClosedState.kernelSubstate ⊂ h.exactClosedState.closedState :=
  h.data.exactClosedState_closureOutput_eq_kernel_closedState_and_kernelProperSubstate

/-- The selected exact closed-state witness simultaneously has pair output
`(K, Σ')` and a concrete extra closed-state element. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState_and_has_extra_state
    (h : UnifiedExactNormalization.{u, v} P) :
    h.exactClosedState.closureOutput =
        (P.Kernel, h.exactClosedState.closedState) ∧
      ∃ x : h.exactClosedState.State,
        x ∈ h.exactClosedState.closedState ∧
          x ∉ h.exactClosedState.kernelSubstate :=
  h.data.exactClosedState_closureOutput_eq_kernel_closedState_and_has_extra_state

/-- Unified exact normalization has the primitive state-transform form
`T_K(Σ) = (K, Σ')`. -/
theorem stateClosure_inputState_eq_kernel_closedState
    (h : UnifiedExactNormalization.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) := by
  rcases h with ⟨hUnified⟩
  exact hUnified.stateClosure_inputState_eq_kernel_closedState

/-- Unified exact normalization keeps the primitive state-transform output and
strict state containment on the same closed-state witness. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate
    (h : UnifiedExactNormalization.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
        S.kernelSubstate ⊂ S.closedState := by
  rcases h with ⟨hUnified⟩
  exact hUnified.stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate

/-- Unified exact normalization carries the full exact-closure pair output
`(K, Σ')`. -/
theorem closureOutput_eq_kernel_closedState
    (h : UnifiedExactNormalization.{u, v} P) :
    ∃ S : ExactClosedState P, S.closureOutput = (P.Kernel, S.closedState) := by
  rcases h with ⟨hUnified⟩
  exact hUnified.closureOutput_eq_kernel_closedState

/-- Unified exact normalization starts from an input state containing the
maintained-kernel part. -/
theorem kernelMemInputState
    (h : UnifiedExactNormalization.{u, v} P) :
    ∃ S : ExactClosedState P, S.kernelPart ∈ S.inputState := by
  rcases h with ⟨hUnified⟩
  exact hUnified.kernelMemInputState

/-- Unified exact normalization keeps the maintained kernel as a proper substate
of the closed state. -/
theorem kernelProperSubstate
    (h : UnifiedExactNormalization.{u, v} P) :
    ∃ S : ExactClosedState P, S.kernelSubstate ⊂ S.closedState := by
  rcases h with ⟨hUnified⟩
  exact hUnified.kernelProperSubstate

/-- Unified exact normalization keeps the exact pair output and strict state
containment on the same closed-state witness. -/
theorem closureOutput_eq_kernel_closedState_and_kernelProperSubstate
    (h : UnifiedExactNormalization.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.closureOutput = (P.Kernel, S.closedState) ∧
        S.kernelSubstate ⊂ S.closedState := by
  rcases h with ⟨hUnified⟩
  exact hUnified.closureOutput_eq_kernel_closedState_and_kernelProperSubstate

/-- Unified exact normalization does not identify the maintained kernel with the
whole closed state. -/
theorem kernelDoesNotExhaustClosedState
    (h : UnifiedExactNormalization.{u, v} P) :
    ∃ S : ExactClosedState P, S.kernelSubstate ≠ S.closedState := by
  rcases h with ⟨hUnified⟩
  exact hUnified.kernelDoesNotExhaustClosedState

/-- Unified exact normalization contains a concrete closed-state witness outside
the maintained-kernel substate. -/
theorem closedStateHasExtraState
    (h : UnifiedExactNormalization.{u, v} P) :
    ∃ S : ExactClosedState P,
      ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate := by
  rcases h with ⟨hUnified⟩
  exact hUnified.closedStateHasExtraState

/-- Unified exact normalization keeps the primitive state-transform output and
a concrete extra closed-state witness on the same closed state. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_closedStateHasExtraState
    (h : UnifiedExactNormalization.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
        ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate := by
  rcases h with ⟨hUnified⟩
  exact hUnified.stateClosure_inputState_eq_kernel_closedState_and_closedStateHasExtraState

/-- Unified exact normalization keeps the exact pair output and a concrete
extra closed-state witness on the same closed state. -/
theorem closureOutput_eq_kernel_closedState_and_closedStateHasExtraState
    (h : UnifiedExactNormalization.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.closureOutput = (P.Kernel, S.closedState) ∧
        ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate := by
  rcases h with ⟨hUnified⟩
  exact hUnified.closureOutput_eq_kernel_closedState_and_closedStateHasExtraState

/-- Unified exact normalization rules out nontrivial projective closure. -/
theorem not_projectivelyClosed
    (h : UnifiedExactNormalization.{u, v} P) : ¬ ProjectivelyClosed P := by
  rcases h with ⟨hUnified⟩
  exact hUnified.not_projectivelyClosed

/-- Unified exact normalization excludes residual scalar closure. -/
theorem rejectsResidualScalarClosure
    (h : UnifiedExactNormalization.{u, v} P) :
    ¬ ResidualScalarClosure P := by
  rcases h with ⟨hUnified⟩
  exact hUnified.rejectsResidualScalarClosure

/-- Unified exact normalization excludes data-carrying residual scalar closures. -/
theorem rejectsResidualScalarClosureData
    (h : UnifiedExactNormalization.{u, v} P)
    (R : ResidualScalarClosureData P) : False := by
  exact h.rejectsResidualScalarClosure R.toResidualScalarClosure

/-- Unified exact normalization retains the scalar-only obstruction that forced
the normalization collapse. -/
theorem scalarOnly
    (h : UnifiedExactNormalization.{u, v} P) :
    ScalarOnlyObstruction.{u, v} P := by
  rcases h with ⟨hUnified⟩
  exact hUnified.scalarOnly

/-- Unified exact normalization says every boundary/contact residue is scalar. -/
theorem boundaryResidue_scalar
    (h : UnifiedExactNormalization.{u, v} P)
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    R.IsScalar :=
  h.scalarOnly.boundaryResidue_scalar R

/-- Unified exact normalization rules out non-radial boundary/contact residue
witnesses. -/
theorem noNonRadialBoundaryResidue
    (h : UnifiedExactNormalization.{u, v} P)
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    ¬ R.HasNonRadialWitness :=
  h.scalarOnly.noNonRadialBoundaryResidue R

/-- Unified exact normalization forces boundary deformation factors to be
constant once boundary factorization data is available. -/
theorem deformationConstant_of_factorization
    (h : UnifiedExactNormalization.{u, v} P)
    (F : BoundaryScalarObstruction.BoundaryFactorizationData.{u, v} P) :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P :=
  h.scalarOnly.deformationConstant_of_factorization F

/-- Unified exact normalization rejects holomorphic nonconstant boundary
deformations once boundary factorization data is available. -/
theorem rejectsHolomorphicNonconstantDeformation
    (h : UnifiedExactNormalization.{u, v} P)
    (F : BoundaryScalarObstruction.BoundaryFactorizationData.{u, v} P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  h.scalarOnly.rejectsHolomorphicNonconstantDeformation F H

/-- The universal selected channel contained in a unified normalization. -/
theorem channelSelection
    (h : UnifiedExactNormalization.{u, v} P) : Nonempty (ChannelSelection P) := by
  rcases h with ⟨hUnified⟩
  exact hUnified.channelSelectionNonempty

/-- The universal channel selection contained in unified exact normalization. -/
noncomputable def selection
    (h : UnifiedExactNormalization.{u, v} P) : ChannelSelection P :=
  (h.data).selection

/-- The concrete selected channel contained in unified exact normalization. -/
noncomputable def selectedChannel
    (h : UnifiedExactNormalization.{u, v} P) : ReproductionChannel P :=
  (h.selection).channel

/-- Every reproduction channel agrees with the unified selected channel. -/
theorem allChannels_eq_selected
    (h : UnifiedExactNormalization.{u, v} P)
    (channel : ReproductionChannel P) :
    channel = h.selectedChannel :=
  (h.selection).all_channels_eq channel

/-- The unified selected channel closes exactly back to the problem kernel. -/
theorem selectedChannel_exact
    (h : UnifiedExactNormalization.{u, v} P) :
    P.Closure h.selectedChannel.normalizedKernel = P.Kernel :=
  h.selectedChannel.exact

/-- Unified exact normalization implies reproduction-channel uniqueness. -/
theorem channelUnique
    (h : UnifiedExactNormalization.{u, v} P) : ReproductionChannelUnique P :=
  h.selection.toReproductionChannelUnique

/-- Unified exact normalization implies the FPL single-channel normalization
proposition. -/
theorem singleNormalizationChannel
    (h : UnifiedExactNormalization.{u, v} P) : SingleNormalizationChannel P :=
  h.selection.toSingleNormalizationChannel

end UnifiedExactNormalization

/-- Data-carrying constructor for Theorem 8.1.

Once the scalar analysis has produced a universal channel selection, the exact
normalization package is a genuine object rather than an opaque marker.
-/
def unified_exact_normalization_data
    (hExact : NonProjectiveExact P)
    (hScalar : ScalarOnlyObstruction.{u, v} P)
    (hSelection : ChannelSelection P) :
    UnifiedExactNormalizationData.{u, v} P where
  nonProjectiveExact := hExact
  scalarOnly := hScalar
  selection := hSelection

/-- The data constructor for Theorem 8.1 retains the supplied channel
selection definitionally. -/
theorem unified_exact_normalization_data_selection
    (hExact : NonProjectiveExact P)
    (hScalar : ScalarOnlyObstruction.{u, v} P)
    (hSelection : ChannelSelection P) :
    (unified_exact_normalization_data hExact hScalar hSelection).selection =
      hSelection :=
  rfl

/-- The data constructor for Theorem 8.1 exposes the supplied selected channel
definitionally. -/
theorem unified_exact_normalization_data_selectedChannel
    (hExact : NonProjectiveExact P)
    (hScalar : ScalarOnlyObstruction.{u, v} P)
    (hSelection : ChannelSelection P) :
    (unified_exact_normalization_data hExact hScalar hSelection).selectedChannel =
      hSelection.channel :=
  rfl

/-- The data constructor for Theorem 8.1 preserves the universal channel
equality supplied by the selected channel package. -/
theorem unified_exact_normalization_data_allChannels_eq_selected
    (hExact : NonProjectiveExact P)
    (hScalar : ScalarOnlyObstruction.{u, v} P)
    (hSelection : ChannelSelection P)
    (channel : ReproductionChannel P) :
    channel =
      (unified_exact_normalization_data hExact hScalar hSelection).selectedChannel :=
  (unified_exact_normalization_data hExact hScalar hSelection).allChannels_eq_selected
    channel

/-- The data constructor for Theorem 8.1 preserves exactness of the supplied
selected channel. -/
theorem unified_exact_normalization_data_selectedChannel_exact
    (hExact : NonProjectiveExact P)
    (hScalar : ScalarOnlyObstruction.{u, v} P)
    (hSelection : ChannelSelection P) :
    P.Closure
      (unified_exact_normalization_data hExact hScalar
        hSelection).selectedChannel.normalizedKernel = P.Kernel :=
  (unified_exact_normalization_data hExact hScalar hSelection).selectedChannel_exact

/-- Theorem 8.1, proposition-facing form. -/
theorem unified_exact_normalization
    (hExact : NonProjectiveExact P)
    (hScalar : ScalarOnlyObstruction.{u, v} P)
    (hSelection : ChannelSelection P) :
    UnifiedExactNormalization.{u, v} P :=
  (unified_exact_normalization_data hExact hScalar
    hSelection).toUnifiedExactNormalization

namespace SelectionHypotheses

/-- Selection hypotheses exclude residual scalar closure through their
non-projective exactness field. -/
theorem rejectsResidualScalarClosure
    (h : SelectionHypotheses.{u, v} P) :
    ¬ ResidualScalarClosure P :=
  exactness_exclusion h.nonProjectiveExact

/-- Selection hypotheses exclude data-carrying residual scalar closures. -/
theorem rejectsResidualScalarClosureData
    (h : SelectionHypotheses.{u, v} P)
    (R : ResidualScalarClosureData P) : False :=
  h.rejectsResidualScalarClosure R.toResidualScalarClosure

end SelectionHypotheses

namespace SelectionHypothesesData

/-- Data-carrying selection hypotheses exclude residual scalar closure through
their retained non-projective exactness field. -/
theorem rejectsResidualScalarClosure
    (D : SelectionHypothesesData.{u, v} P) :
    ¬ ResidualScalarClosure P :=
  exactness_exclusion D.nonProjectiveExact

/-- Data-carrying selection hypotheses exclude named residual scalar closure
witnesses. -/
theorem rejectsResidualScalarClosureData
    (D : SelectionHypothesesData.{u, v} P)
    (R : ResidualScalarClosureData P) : False :=
  D.rejectsResidualScalarClosure R.toResidualScalarClosure

/-- The data-level rejection agrees with the proposition-level route obtained
by forgetting to `SelectionHypotheses`. -/
theorem rejectsResidualScalarClosure_eq_toSelectionHypotheses
    (D : SelectionHypothesesData.{u, v} P)
    (R : ResidualScalarClosureData P) :
    D.rejectsResidualScalarClosureData R =
      D.toSelectionHypotheses.rejectsResidualScalarClosureData R :=
  rfl

end SelectionHypothesesData

namespace SelectionHypotheses

/-- Selection hypotheses plus a channel selection produce the theorem-8.1
unified exact-normalization data object. -/
def toUnifiedExactNormalizationData
    (h : SelectionHypotheses.{u, v} P)
    (selection : ChannelSelection P) :
    UnifiedExactNormalizationData.{u, v} P :=
  unified_exact_normalization_data h.nonProjectiveExact h.scalarOnly selection

/-- Selection hypotheses plus a channel selection produce unified exact
normalization as a proposition. -/
theorem toUnifiedExactNormalization
    (h : SelectionHypotheses.{u, v} P)
    (selection : ChannelSelection P) :
    UnifiedExactNormalization.{u, v} P :=
  ⟨h.toUnifiedExactNormalizationData selection⟩

end SelectionHypotheses

namespace SelectionHypothesesData

/-- Data-carrying selection hypotheses plus a channel selection produce the
theorem-8.1 unified exact-normalization data object without first forgetting to
the proposition-level wrapper. -/
def toUnifiedExactNormalizationData
    (D : SelectionHypothesesData.{u, v} P)
    (selection : ChannelSelection P) :
    UnifiedExactNormalizationData.{u, v} P :=
  unified_exact_normalization_data D.nonProjectiveExact D.scalarOnly selection

@[simp]
theorem toUnifiedExactNormalizationData_selection
    (D : SelectionHypothesesData.{u, v} P)
    (selection : ChannelSelection P) :
    (D.toUnifiedExactNormalizationData selection).selection = selection :=
  rfl

@[simp]
theorem toUnifiedExactNormalizationData_selectedChannel
    (D : SelectionHypothesesData.{u, v} P)
    (selection : ChannelSelection P) :
    (D.toUnifiedExactNormalizationData selection).selectedChannel =
      selection.channel :=
  rfl

/-- The data-level unified-normalization constructor agrees definitionally with
the route obtained after forgetting to proposition-level selection hypotheses. -/
theorem toUnifiedExactNormalizationData_eq_toSelectionHypotheses
    (D : SelectionHypothesesData.{u, v} P)
    (selection : ChannelSelection P) :
    D.toUnifiedExactNormalizationData selection =
      D.toSelectionHypotheses.toUnifiedExactNormalizationData selection :=
  rfl

/-- Data-carrying selection hypotheses plus a channel selection produce unified
exact normalization as a proposition. -/
theorem toUnifiedExactNormalization
    (D : SelectionHypothesesData.{u, v} P)
    (selection : ChannelSelection P) :
    UnifiedExactNormalization.{u, v} P :=
  ⟨D.toUnifiedExactNormalizationData selection⟩

end SelectionHypothesesData

end NoFreeParameters
end Drk
