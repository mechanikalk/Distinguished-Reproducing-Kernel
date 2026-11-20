import Drk.Papers.NoFreeParameters.ActualLeviPhaseEnergy

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL ActualLeviPhaseEnergy GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ActualKernelPhaseCovector ProducedBoundaryResponse PhaseSectionCalculation
open RecursivePhaseWitness

private theorem seed_admitted (compact : Bool) :
    GluedAdmitted compact Unit (phaseSeed compact 1) :=
  phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ))

-- Both maintained signs have the same unhalved scalar Levi energy.
example (compact : Bool) :
    leviEnergy (phaseSeed compact 1) (phaseSeed compact 1).direction
      (Complex.I • (phaseSeed compact 1).direction) = -8 :=
  entering_pair_energy (seed_admitted compact)

-- Actual phase energies retain the sign-specific original kernel coefficient.
example : actualPhaseCovector (phaseSeed false 1)
    (BoundaryLeviLayer.leviBracket (producedAnchor (phaseSeed false 1))
      (phaseSeed false 1).direction (Complex.I • (phaseSeed false 1).direction)) = -2 :=
  entering_pair_phase_energy (seed_admitted false)

example : actualPhaseCovector (phaseSeed true 1)
    (BoundaryLeviLayer.leviBracket (producedAnchor (phaseSeed true 1))
      (phaseSeed true 1).direction (Complex.I • (phaseSeed true 1).direction)) = -6 / 5 :=
  entering_pair_phase_energy (seed_admitted true)

-- A bundled real bilinear form, rather than the ambient non-horizontal
-- bracket expression, is available to the contact pullback interface.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (z w : ℂ) :
    leviEnergy s (z • s.direction) (w • s.direction) = horizontalEnergyForm z w :=
  coordinate_energy hs z w

#print axioms leviEnergy_formula
#print axioms entering_pair_energy
#print axioms coordinate_energy
#print axioms leviEnergy_transport
#print axioms phase_levi_energy
#print axioms entering_pair_phase_energy
