import Drk.Papers.NoFreeParameters.BoundaryLineConnections

/-!
Contradiction from a boundary-intrinsic line readout, even when full inputs move.

The original field-selection argument needs either a fixed complete input or
a calculation that the primitive readout depends only on preserved boundary
data. This module expresses the latter implication precisely. It does not
infer such descent from uniqueness of a state, kernel preservation, or the
word "canonical", and adds no field to the reproductive datum.

The specification can be the full reproductive relation or an analytic
presentation specification. A hypothetical output suffices for contradiction;
no successful quaternionic or octonionic return is constructed first.
-/

noncomputable section
namespace Drk.FPL.BoundaryReadoutDescent

open BoundaryInvariantLine

variable {G V State Y Base : Type*} [AddCommGroup V] [Module ℝ V]

/-- Calculated descent to the same boundary data replaces literal full-input
fixedness. The output state itself is allowed to change under transport. -/
-- Review role: BRIDGE | BoundaryReadoutDescent.invariant_of_base_descent
theorem invariant_of_base_descent
    (rho : G → V ≃ₗ[ℝ] V) (R : State → Y → Prop)
    (stateMap : G → State → State) (outputMap : G → Y → Y)
    (hpreserves : ∀ g, ∀ {s y}, R s y → R (stateMap g s) (outputMap g y))
    (base : State → Base) (readout : Y → Submodule ℝ V)
    (hdescent : ∀ {s t y z}, R s y → R t z → base s = base t →
      readout y = readout z)
    (hreadout : ∀ g y x, x ∈ readout y → rho g x ∈ readout (outputMap g y))
    {s : State} {y : Y} (hy : R s y)
    (hbase : ∀ g, base (stateMap g s) = base s) :
    Invariant rho (readout y) := by
  intro g x hx
  have hline := hdescent (hpreserves g hy) hy (hbase g)
  simpa only [hline] using hreadout g y x hx

/-- A no-line boundary symmetry family excludes any purported specified
output with a rank-one primitive readout descending to the preserved data. -/
-- Review role: MAIN | BoundaryReadoutDescent.specified_line_excluded_of_base_descent
theorem specified_line_excluded_of_base_descent
    (rho : G → V ≃ₗ[ℝ] V) (hno : ¬ HasInvariantLine rho)
    (R : State → Y → Prop)
    (stateMap : G → State → State) (outputMap : G → Y → Y)
    (hpreserves : ∀ g, ∀ {s y}, R s y → R (stateMap g s) (outputMap g y))
    (base : State → Base) (readout : Y → Submodule ℝ V)
    (hdescent : ∀ {s t y z}, R s y → R t z → base s = base t →
      readout y = readout z)
    (hreadout : ∀ g y x, x ∈ readout y → rho g x ∈ readout (outputMap g y))
    {s : State} {y : Y} (hbase : ∀ g, base (stateMap g s) = base s)
    (hrank : Module.finrank ℝ (readout y) = 1) : ¬ R s y := by
  intro hy
  exact hno ⟨readout y, hrank, invariant_of_base_descent rho R stateMap outputMap
    hpreserves base readout hdescent hreadout hy hbase⟩

/-- If a covariant rank-one output exists despite the no-line representation,
some symmetry preserving the base data must change its line readout. Thus
full-input dependence cannot silently be replaced by boundary-only descent. -/
-- Review role: MAIN | BoundaryReadoutDescent.exists_same_base_different_readout
theorem exists_same_base_different_readout
    (rho : G → V ≃ₗ[ℝ] V) (hno : ¬ HasInvariantLine rho)
    (R : State → Y → Prop)
    (stateMap : G → State → State) (outputMap : G → Y → Y)
    (hpreserves : ∀ g, ∀ {s y}, R s y → R (stateMap g s) (outputMap g y))
    (base : State → Base) (readout : Y → Submodule ℝ V)
    (hreadout : ∀ g y x, x ∈ readout y → rho g x ∈ readout (outputMap g y))
    {s : State} {y : Y} (hy : R s y)
    (hbase : ∀ g, base (stateMap g s) = base s)
    (hrank : Module.finrank ℝ (readout y) = 1) :
    ∃ g, R (stateMap g s) (outputMap g y) ∧
      base (stateMap g s) = base s ∧ readout (outputMap g y) ≠ readout y := by
  have hex : ∃ g, readout (outputMap g y) ≠ readout y := by
    by_contra! h
    apply hno
    refine ⟨readout y, hrank, ?_⟩
    intro g x hx
    simpa only [h g] using hreadout g y x hx
  obtain ⟨g, hg⟩ := hex
  exact ⟨g, hpreserves g hy, hbase g, hg⟩

end Drk.FPL.BoundaryReadoutDescent
