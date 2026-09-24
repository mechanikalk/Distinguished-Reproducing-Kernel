import Mathlib.Analysis.InnerProductSpace.Basic

/-!
Real scalars on a complex inner product space, as one scoped instance pair.

Mathlib's `NormedSpace.complexToReal` is definitionally the same structure,
but instance search does not always find it at the transparency these files
need. `open scoped Drk.RealScalars` in a file instead of re-declaring the two
local instances.
-/

namespace Drk.RealScalars

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable scoped instance realNormedSpace : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H

scoped instance realTower : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v

end Drk.RealScalars
