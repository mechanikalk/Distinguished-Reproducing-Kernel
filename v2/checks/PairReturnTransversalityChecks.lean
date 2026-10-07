import Drk.Papers.NoFreeParameters.PairReturnTransversality
import Drk.Papers.NoFreeParameters.ProducedFrameNondegeneracy

noncomputable section
open Matrix Filter Topology
open Drk.FPL.PairReturnTransversality Drk.FPL.CommutatorSelection
open Drk.FPL.KernelJetCarrier Drk.FPL.SectionPresentationTransport
open Drk.FPL.GlobalReturnSelection Drk.FPL.SectionFrameReconstruction

#print axioms noncollinear_of_pairBlock_det
#print axioms noncollinear_of_tangent_quadratic
#print axioms noncollinear_twoTerm_of_tangent_quadratic
#print axioms noncollinear_twoTerm_of_local_kernel_return
#print axioms noncollinear_of_reproductive_branch
#print axioms evaluated_noncollinear_of_reproductive_branch
#print axioms actual_decoded_noncollinear_of_reproductive_branch

-- Integration check: the same actual branch + presentation evaluation feeds
-- the weaker stabilizer selector. Neither transversality nor a quadratic is
-- an extra input. Actual output fixedness and the stage formula remain visible.
section ActualSelection
variable (compact : Bool) (m : ℕ) (a : Fin (m + 2)) (v : Coordinate m)
local notation "u" => (Pi.single a (1 : ℂ) : Coordinate m)

example {State I : Type*} (kernelIn : State → Kernel m)
    (extra : State → Prop) (next : State → State)
    [TopologicalSpace (Kernel m × State)]
    (D : (proposal compact m u v kernelIn extra next).AdmittedDomain)
    (B : D.ReproductiveBranch)
    (A : Drk.DRK.Analytic.Presentations State (Kernel m × State) I)
    (l : Filter I) [NeBot l]
    (hreal : Drk.DRK.Analytic.Realizes A l
      (proposal compact m u v kernelIn extra next))
    (s : State) (readout : Kernel m × State → ((Fin (m + 2) → ℂ) → ℂ))
    (hreadout : Continuous readout) (q : A.presentation s) (r : ℂ) (hr : r ≠ 0)
    (e : I → Expansion compact (m + 3) (kernelSection compact (m + 3) (r • u)))
    (hcalc : ∀ᶠ j in l, readout (A.value s q j) =
      evaluate compact (m + 3) (tangentGenerator u v)
        (kernelSection compact (m + 3) (r • u)) (e j))
    (hfixed : ∀ U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 → U.mulVec u = u →
      U.mulVec (labelFromSection (m + 3)
        (readout (returnedKernel m u v kernelIn s, next s))) =
      labelFromSection (m + 3) (readout (returnedKernel m u v kernelIn s, next s))) :
    m + 2 = 2 := by
  apply Drk.FPL.ProducedFrameNondegeneracy.dimension_eq_two_of_fixed_noncollinear_vector
    a _ hfixed
  exact actual_decoded_noncollinear_of_reproductive_branch compact m u v
    kernelIn extra next D B A l hreal s readout hreadout q r hr e hcalc

end ActualSelection
