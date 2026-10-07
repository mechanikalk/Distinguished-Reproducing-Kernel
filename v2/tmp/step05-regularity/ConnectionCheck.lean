import Drk.Papers.NoFreeParameters.KernelGeometryBridge

noncomputable section
open Drk.DRK Drk.FPL Filter Topology

section
variable {K H : Type*} [Zero K] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v

-- Connect Step 05 to the SAME verified local output formula. There is no
-- independent differentiability input and no new state or admission object.
-- This checks the connection, not derivation of hact from abstract closure.
example (P : ClosureProposal K H) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch)
    (Q : H →L[ℂ] H) (a b : ℝ)
    (hact : ∀ s, D.admitted s → ∀ᶠ x in 𝓝 s,
      P.action x = some (P.kernel, ReturnInvariant.twoTerm Q a b x))
    {s v : H} (hv : RecursiveResponse.AdmittedVariation P D s v) (n : ℕ) :
    RecursiveResponse.AdmittedVariation P D
      (RecursiveResponse.orbit P n s) (RecursiveResponse.transport P n s v) := by
  apply hv.iterate B
  intro s hs
  exact (WholeStateResponse.hasResponse_of_local_action P (hact s hs)
    ((ReturnInvariant.twoTerm Q a b).restrictScalars ℝ).hasFDerivAt).differentiableAt
end
