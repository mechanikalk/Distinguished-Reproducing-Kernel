import Drk.Papers.NoFreeParameters.QuaternionicBoundaryObstruction
import Drk.Papers.NoFreeParameters.OctonionicBoundaryObstruction
import Drk.Papers.NoFreeParameters.BoundaryReadoutDescent

/-!
Conditional exclusion using the calculated H/O boundary symmetry families.

These endpoints start with a hypothetical specified output, not a constructed
successful return. The complete reproductive specification must supply its
transport law and a rank-one primitive readout. Invariance is obtained either
from complete-input fixedness and output uniqueness (the existing generic
endpoint), or from a proved descent of that readout to preserved boundary data
(the specialized endpoints below). No such descent is postulated as a new
field of ClosureProposal. In particular, a determinant line is not silently
identified with the primitive bracket layer.
-/

noncomputable section
namespace Drk.FPL.NoncomplexBoundarySelection

variable {State Y Base : Type*}

/-- The quaternionic reference boundary excludes a specified primitive line
that depends only on the boundary data preserved by its actual unit rotations. -/
-- Review role: MAIN | NoncomplexBoundarySelection.quaternionic_excluded_of_descent
theorem quaternionic_excluded_of_descent
    (R : State → Y → Prop)
    (stateMap : {q : Quaternion ℝ // Quaternion.normSq q = 1} → State → State)
    (outputMap : {q : Quaternion ℝ // Quaternion.normSq q = 1} → Y → Y)
    (hpreserves : ∀ g, ∀ {s y}, R s y → R (stateMap g s) (outputMap g y))
    (base : State → Base) (readout : Y → Submodule ℝ (Fin 3 → ℝ))
    (hdescent : ∀ {s t y z}, R s y → R t z → base s = base t →
      readout y = readout z)
    (hreadout : ∀ g y x, x ∈ readout y →
      QuaternionicBoundaryObstruction.unitQuaternionRotations g x ∈
        readout (outputMap g y))
    {s : State} {y : Y} (hbase : ∀ g, base (stateMap g s) = base s)
    (hrank : Module.finrank ℝ (readout y) = 1) : ¬ R s y :=
  BoundaryReadoutDescent.specified_line_excluded_of_base_descent
    QuaternionicBoundaryObstruction.unitQuaternionRotations
    QuaternionicBoundaryObstruction.no_invariant_vertical_line R stateMap outputMap
    hpreserves base readout hdescent hreadout hbase hrank

/-- Just two multiplication-preserving octonion automorphisms already exclude
a specified primitive line descending to their preserved boundary data. -/
-- Review role: MAIN | NoncomplexBoundarySelection.octonionic_excluded_of_descent
theorem octonionic_excluded_of_descent
    (R : State → Y → Prop) (stateMap : Bool → State → State)
    (outputMap : Bool → Y → Y)
    (hpreserves : ∀ g, ∀ {s y}, R s y → R (stateMap g s) (outputMap g y))
    (base : State → Base) (readout : Y → Submodule ℝ (Fin 7 → ℝ))
    (hdescent : ∀ {s t y z}, R s y → R t z → base s = base t →
      readout y = readout z)
    (hreadout : ∀ g y x, x ∈ readout y →
      OctonionicBoundaryObstruction.verticalSymmetry g x ∈ readout (outputMap g y))
    {s : State} {y : Y} (hbase : ∀ g, base (stateMap g s) = base s)
    (hrank : Module.finrank ℝ (readout y) = 1) : ¬ R s y :=
  BoundaryReadoutDescent.specified_line_excluded_of_base_descent
    OctonionicBoundaryObstruction.verticalSymmetry
    OctonionicBoundaryObstruction.no_invariant_line R stateMap outputMap
    hpreserves base readout hdescent hreadout hbase hrank

end Drk.FPL.NoncomplexBoundarySelection
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
