import Drk.Papers.NoFreeParameters.ActualReturnJetCoverage

noncomputable section
open Drk.DRK Drk.FPL Drk.FPL.ActualReturnJetCoverage
open KernelJetCarrier CommutatorSelection

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ

#print axioms probe_in_ball
#print axioms basis_jet_law_add_flat
#print axioms unitary_of_exact_basis_jets
#print axioms quadratic_of_actual_output_basis_jets
#print axioms dimension_le_two_of_actual_output_basis_jets
#print axioms dimension_two_of_actual_output_basis_jets
#print axioms higher_dimension_actual_output_probe_failure
#print axioms constructed_output_basis_jets

-- The existing action supplies the observable law without requesting a
-- separate return identity, Gram matrix, or dimension lower bound.
example (compact : Bool) (m : ℕ) {State : Type*}
    (u v : GlobalReturnSelection.Coordinate m)
    (kernelIn : State → GlobalReturnSelection.Kernel m)
    (extra : State → Prop) (next : State → State) {s t : State}
    (hcarry : kernelIn s = kernel compact (m + 1))
    (hout : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).ExactReturn s t)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) : m = 2 :=
  dimension_two_of_actual_output_basis_jets compact m
    (GlobalReturnSelection.proposal compact m u v kernelIn extra next) rfl u v
    (GlobalReturnSelection.actual_output compact m u v kernelIn extra next s) hout
    (constructed_output_basis_jets compact m u v kernelIn hcarry) hu htrace

-- No constructor identity is assumed for this arbitrary proposal.
example (compact : Bool) {State : Type*}
    (P : ClosureProposal (GlobalReturnSelection.Kernel 3) State)
    (hkernel : P.kernel = kernel compact 4) (u v : Fin 3 → ℂ)
    {s t t' : State} {k : GlobalReturnSelection.Kernel 3}
    (hout : P.action s = some (k, t))
    (hjets : BasisJetLaw 3 4 (tangentGenerator u v) k) :
    ¬ P.ExactReturn s t' := by
  intro hexact
  have h := dimension_le_two_of_actual_output_basis_jets
    compact 3 P hkernel u v hout hexact hjets
  omega

-- A nonzero quadratic kernel correction has zero tested first jets.
-- Thus the certificate does not assert equality of whole output functions.
example (m p : ℕ) (R : Matrix (Fin m) (Fin m) ℂ)
    (k : GlobalReturnSelection.Kernel m) (hk : BasisJetLaw m p R k) :
    BasisJetLaw m p R (k + fun z w => overlap z w ^ 2) := by
  apply basis_jet_law_add_flat m p R k _ hk
  intro i j
  have hd := (((hasDerivAt_id (0 : ℂ)).mul_const
    (overlap (probe m j) (basisVector m i))).pow 2).comp_ofReal (z := (0 : ℝ))
  simpa [overlap_real_smul_right] using hd
