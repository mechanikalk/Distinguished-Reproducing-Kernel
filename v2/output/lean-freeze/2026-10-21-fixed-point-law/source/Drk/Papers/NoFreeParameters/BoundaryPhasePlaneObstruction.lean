import Drk.Papers.NoFreeParameters.QuaternionicBoundaryObstruction
import Drk.Papers.NoFreeParameters.OctonionicBoundaryObstruction
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
A real phase plane consisting of a radial direction and one nonzero primitive
direction cannot avoid the primitive invariant-line obstruction. For an action
fixing the radial coordinate, preserving R times span(v) is equivalent to
preserving the real line span(v). The already calculated quaternionic and
octonionic reference vertical actions therefore prohibit such a plane.
The whole normal carrier R times V is still preserved by these linear
equivalences; the obstruction concerns choosing just one primitive direction.

The descent endpoint explicitly records the needed geometric calculation:
the plane must be a covariant readout of boundary data fixed by the required
transports. It does not identify reference boundary symmetries with complete
input symmetries, or derive a field-neutral primitive readout from DRK. In the
quaternionic model the vertical coordinates equal the bracket-generated layer
only when the horizontal quaternionic dimension is positive.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.BoundaryPhasePlaneObstruction

open BoundaryInvariantLine

/-- The full metric normal carrier transports without choosing a scalar
field: a real isometry carrying the horizontal subspace carries its orthogonal
complement. No conclusion about the normal carrier's rank is asserted. -/
-- Review role: MAIN | BoundaryPhasePlaneObstruction.metric_normal_transport
theorem metric_normal_transport {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (H : Submodule ℝ E) (H' : Submodule ℝ F)
    (hhorizontal : H.map U.toLinearEquiv.toLinearMap = H') :
    H.orthogonal.map U.toLinearEquiv.toLinearMap = H'.orthogonal := by
  rw [H.map_orthogonal_equiv U, hhorizontal]

variable {G V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Radial direction together with one specified primitive real line. -/
-- Review role: SUPPORT | BoundaryPhasePlaneObstruction.phasePlane
def phasePlane (v : V) : Submodule ℝ (ℝ × V) :=
  (⊤ : Submodule ℝ ℝ).prod (Submodule.span ℝ {v})

/-- The normal action fixes the radial coordinate and retains the full
specified primitive-layer action, rather than projecting it to one line. -/
-- Review role: SUPPORT | BoundaryPhasePlaneObstruction.normalAction
def normalAction (ρ : G → V ≃ₗ[ℝ] V) (g : G) :
    (ℝ × V) ≃ₗ[ℝ] (ℝ × V) :=
  (LinearEquiv.refl ℝ ℝ).prodCongr (ρ g)

/-- Membership in this plane constrains precisely the primitive component. -/
-- Review role: BRIDGE | BoundaryPhasePlaneObstruction.mem_phasePlane
theorem mem_phasePlane (v : V) (x : ℝ × V) :
    x ∈ phasePlane v ↔ x.2 ∈ Submodule.span ℝ {v} := by
  simp only [phasePlane, Submodule.mem_prod, Submodule.mem_top, true_and]

/-- Every reference action fixes all radial data pointwise. -/
-- Review role: BRIDGE | BoundaryPhasePlaneObstruction.normalAction_fixes_radial
theorem normalAction_fixes_radial (ρ : G → V ≃ₗ[ℝ] V) (g : G) (r : ℝ) :
    normalAction ρ g (r, 0) = (r, 0) := by
  apply Prod.ext
  · rfl
  · exact map_zero (ρ g)

/-- A fixed radial coordinate does not absorb a rotating primitive line.
The radial-plus-primitive plane is invariant exactly when that line is. -/
-- Review role: MAIN | BoundaryPhasePlaneObstruction.phasePlane_invariant_iff
theorem phasePlane_invariant_iff (ρ : G → V ≃ₗ[ℝ] V) (v : V) :
    Invariant (normalAction ρ) (phasePlane v) ↔
      Invariant ρ (Submodule.span ℝ {v}) := by
  constructor
  · intro h g x hx
    have hmem : (0, x) ∈ phasePlane v := (mem_phasePlane v _).mpr hx
    exact (mem_phasePlane v _).mp (h g (0, x) hmem)
  · intro h g x hx
    apply (mem_phasePlane v _).mpr
    exact h g x.2 ((mem_phasePlane v x).mp hx)

/-- Absence of an invariant primitive line also excludes a nontrivial phase
plane that adds only the fixed radial direction to it. -/
-- Review role: MAIN | BoundaryPhasePlaneObstruction.no_invariant_phasePlane
theorem no_invariant_phasePlane (ρ : G → V ≃ₗ[ℝ] V)
    (hno : ¬ HasInvariantLine ρ) {v : V} (hv : v ≠ 0) :
    ¬ Invariant (normalAction ρ) (phasePlane v) := by
  intro h
  exact hno ⟨Submodule.span ℝ {v}, finrank_span_singleton hv,
    (phasePlane_invariant_iff ρ v).mp h⟩

/-- The calculated quaternionic vertical isotropy fixes radial data but
preserves no radial-plus-single-primitive phase plane. -/
-- Review role: MAIN | BoundaryPhasePlaneObstruction.quaternionic_phasePlane_obstruction
theorem quaternionic_phasePlane_obstruction
    {v : QuaternionicBoundaryObstruction.Vertical} (hv : v ≠ 0) :
    ¬ Invariant (normalAction QuaternionicBoundaryObstruction.unitQuaternionRotations)
      (phasePlane v) :=
  no_invariant_phasePlane _ QuaternionicBoundaryObstruction.no_invariant_vertical_line hv

/-- The existing octonionic reference symmetries yield the same obstruction,
without introducing octonionic scalar multiplication on a complex line. -/
-- Review role: MAIN | BoundaryPhasePlaneObstruction.octonionic_phasePlane_obstruction
theorem octonionic_phasePlane_obstruction
    {v : OctonionicBoundaryObstruction.Vertical} (hv : v ≠ 0) :
    ¬ Invariant (normalAction OctonionicBoundaryObstruction.verticalSymmetry)
      (phasePlane v) :=
  no_invariant_phasePlane _ OctonionicBoundaryObstruction.no_invariant_line hv

/-- A plane that descends covariantly to fixed boundary data would be
invariant. The line obstruction therefore tests precisely that descent,
without assuming that a complete configuration is fixed. -/
-- Review role: MAIN | BoundaryPhasePlaneObstruction.descended_phasePlane_excluded
theorem descended_phasePlane_excluded {Data : Type*}
    (ρ : G → V ≃ₗ[ℝ] V) (hno : ¬ HasInvariantLine ρ)
    (dataAction : G → Data → Data) (readout : Data → Submodule ℝ (ℝ × V))
    (hcov : ∀ g d x, x ∈ readout d → normalAction ρ g x ∈ readout (dataAction g d))
    {d : Data} (hfixed : ∀ g, dataAction g d = d)
    {v : V} (hv : v ≠ 0) (hread : readout d = phasePlane v) : False := by
  apply no_invariant_phasePlane ρ hno hv
  intro g x hx
  have hmem : x ∈ readout d := by rw [hread]; exact hx
  have h := hcov g d x hmem
  simpa only [hfixed g, hread] using h

end Drk.FPL.BoundaryPhasePlaneObstruction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
