import Drk.Papers.NoFreeParameters.GlobalReturnSuccessor

/-! Paper-support slice; retained declaration bodies are unchanged. -/
noncomputable section
namespace Drk.FPL.ActualKernelChernJet
open KernelJetCarrier GlobalReturnSuccessor

/-- The unchanged compact/noncompact diagonal denominator. -/
-- Review role: SUPPORT | ActualKernelChernJet.diagonalBase
def diagonalBase (compact : Bool) (z : Vec) : ℝ :=
  if compact then 1 + ∑ i, Complex.normSq (z i) else 1 - ∑ i, Complex.normSq (z i)

/-- The local unitary-frame coefficient obtained from the kernel-line
potential -log K(z,z); overlap is linear in its first argument. -/
-- Review role: SUPPORT | ActualKernelChernJet.unitaryConnection
def unitaryConnection (compact : Bool) (z v : Vec) : ℂ :=
  ((-3 / (2 * diagonalBase compact z) : ℝ) : ℂ) * (overlap v z - overlap z v)

end Drk.FPL.ActualKernelChernJet
