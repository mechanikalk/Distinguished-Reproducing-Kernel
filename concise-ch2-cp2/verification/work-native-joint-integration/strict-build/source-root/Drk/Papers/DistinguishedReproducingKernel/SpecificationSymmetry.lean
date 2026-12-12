-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.DistinguishedReproducingKernel.Analytic
import Mathlib.Topology.Homeomorph.Defs

/-!
Symmetry of an independently specified output.

Preservation of a relation and uniqueness of its output imply output covariance.
For the analytic specification, preservation is proved from a reversible transport
of all allowed presentations and covariance of their normalized evaluated values.
The same filter is used on both sides. The realized partial action is then
transported using `Analytic.Realizes`; its covariance is not an input.

These theorems do not equip an arbitrary `ClosureProposal` with a symmetry. The
presentation equivalences, value calculation, and realization link remain explicit
supplier hypotheses, and add no fields to the core proposal.
-/

namespace Drk.DRK.SpecificationSymmetry

universe u v

/-- Local uniqueness suffices: neither output existence nor uniqueness is needed
outside the transformed input under consideration. -/
-- Review role: SUPPORT | SpecificationSymmetry.unique_output_transport
theorem unique_output_transport {State : Type u} {Y : Type v}
    (R : State → Y → Prop) (stateMap : State → State) (outputMap : Y → Y)
    {s : State} {y z : Y} (hy : R s y) (hz : R (stateMap s) z)
    (hunique : ∀ {x y}, R (stateMap s) x → R (stateMap s) y → x = y)
    (hpreserves : ∀ {y}, R s y → R (stateMap s) (outputMap y)) :
    z = outputMap y :=
  hunique hz (hpreserves hy)

/-- Preservation of the output relation and uniqueness identify the transformed
output. The relation can describe a full specification independently of an action. -/
-- Review role: SUPPORT | SpecificationSymmetry.relation_output_equivariant
theorem relation_output_equivariant {State : Type u} {Y : Type v}
    (R : State → Y → Prop)
    (hunique : ∀ {s x y}, R s x → R s y → x = y)
    (stateMap : State → State) (outputMap : Y → Y)
    (hpreserves : ∀ {s y}, R s y → R (stateMap s) (outputMap y))
    {s : State} {y z : Y} (hy : R s y) (hz : R (stateMap s) z) :
    z = outputMap y :=
  unique_output_transport R stateMap outputMap hy hz hunique hpreserves

/-- A symmetry fixing the input fixes its unique specified output. -/
-- Review role: SUPPORT | SpecificationSymmetry.relation_output_fixed
theorem relation_output_fixed {State : Type u} {Y : Type v}
    (R : State → Y → Prop)
    (hunique : ∀ {s x y}, R s x → R s y → x = y)
    (stateMap : State → State) (outputMap : Y → Y)
    (hpreserves : ∀ {s y}, R s y → R (stateMap s) (outputMap y))
    {s : State} {y : Y} (hs : stateMap s = s) (hy : R s y) :
    outputMap y = y := by
  apply hunique (s := s) ?_ hy
  simpa only [hs] using hpreserves hy

end Drk.DRK.SpecificationSymmetry

namespace Drk.DRK.Analytic

open Filter Topology

universe u v w

namespace Presentations

variable {State : Type u} {Y : Type v} {I : Type w} [TopologicalSpace Y]
    (A : Presentations State Y I) (l : Filter I)
    (stateEquiv : State ≃ State) (outputEquiv : Y ≃ₜ Y)
    (presentationEquiv : ∀ s, A.presentation s ≃ A.presentation (stateEquiv s))
    (hvalue : ∀ s p i,
      A.value (stateEquiv s) (presentationEquiv s p) i = outputEquiv (A.value s p i))

include hvalue

/-- Transport every allowed presentation, in both directions. Continuity and the
evaluated-value calculation then transport the common-limit specification. No
separation or nontrivial-filter hypothesis is needed for this equivalence. -/
-- Review role: BRIDGE | SpecificationSymmetry.stableAt_transport_iff
theorem stableAt_transport_iff {s : State} {y : Y} :
    A.StableAt l (stateEquiv s) (outputEquiv y) ↔ A.StableAt l s y := by
  constructor
  · intro h p
    have ht := outputEquiv.symm.continuous.continuousAt.tendsto.comp
      (h (presentationEquiv s p))
    simpa only [Function.comp_def, hvalue, Homeomorph.symm_apply_apply] using ht
  · intro h q
    obtain ⟨p, rfl⟩ := (presentationEquiv s).surjective q
    have ht := outputEquiv.continuous.continuousAt.tendsto.comp (h p)
    simpa only [Function.comp_def, ← hvalue] using ht

/-- Once stability has a unique value, an input stabilizer fixes that value.
Hausdorff separation and `NeBot` are used here exactly for limit uniqueness. -/
-- Review role: BRIDGE | SpecificationSymmetry.stable_output_fixed
theorem stable_output_fixed [T2Space Y] [NeBot l] {s : State} {y : Y}
    (hs : stateEquiv s = s) (hy : A.StableAt l s y) : outputEquiv y = y := by
  have ht := (A.stableAt_transport_iff l stateEquiv outputEquiv presentationEquiv
    hvalue).mpr hy
  rw [hs] at ht
  exact A.stable_unique l ht hy

end Presentations

section RealizedAction

variable {Kernel : Type v} {State : Type u} {I : Type w} [Zero Kernel]
    [TopologicalSpace (Kernel × State)]
    (A : Presentations State (Kernel × State) I) (l : Filter I)
    (P : ClosureProposal Kernel State) (hrealizes : Realizes A l P)
    (stateEquiv : State ≃ State) (outputEquiv : (Kernel × State) ≃ₜ (Kernel × State))
    (presentationEquiv : ∀ s, A.presentation s ≃ A.presentation (stateEquiv s))
    (hvalue : ∀ s p i,
      A.value (stateEquiv s) (presentationEquiv s p) i = outputEquiv (A.value s p i))

include hrealizes hvalue

/-- The actual output equation follows from analytic specification transport and
the realization link. No covariance equation for `P.action` is assumed. -/
-- Review role: BRIDGE | SpecificationSymmetry.action_output_transport_iff
theorem action_output_transport_iff {s : State} {y : Kernel × State} :
    P.action (stateEquiv s) = some (outputEquiv y) ↔ P.action s = some y := by
  rw [hrealizes, hrealizes]
  exact A.stableAt_transport_iff l stateEquiv outputEquiv presentationEquiv hvalue

/-- Covariance includes undefined inputs: their transformed inputs also have no
output. Reversibility is essential to this conclusion about the partial domain. -/
-- Review role: BRIDGE | SpecificationSymmetry.action_transport
theorem action_transport (s : State) :
    P.action (stateEquiv s) = (P.action s).map outputEquiv := by
  cases hout : P.action s with
  | none =>
      cases htrans : P.action (stateEquiv s) with
      | none => rfl
      | some y =>
          have hy : P.action (stateEquiv s) = some (outputEquiv (outputEquiv.symm y)) := by
            simpa only [Homeomorph.apply_symm_apply] using htrans
          have horiginal := (action_output_transport_iff A l P hrealizes stateEquiv
            outputEquiv presentationEquiv hvalue).mp hy
          rw [hout] at horiginal
          cases horiginal
  | some y =>
      exact (action_output_transport_iff A l P hrealizes stateEquiv outputEquiv
        presentationEquiv hvalue).mpr hout

/-- The realized analytic domain is invariant under the supplied symmetry. -/
-- Review role: BRIDGE | SpecificationSymmetry.wellDefined_transport_iff
theorem wellDefined_transport_iff (s : State) :
    P.WellDefined (stateEquiv s) ↔ P.WellDefined s := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨outputEquiv.symm y, ?_⟩
    apply (action_output_transport_iff A l P hrealizes stateEquiv outputEquiv
      presentationEquiv hvalue).mp
    simpa only [Homeomorph.apply_symm_apply] using hy
  · rintro ⟨y, hy⟩
    exact ⟨outputEquiv y, (action_output_transport_iff A l P hrealizes stateEquiv
      outputEquiv presentationEquiv hvalue).mpr hy⟩

end RealizedAction
end Drk.DRK.Analytic
