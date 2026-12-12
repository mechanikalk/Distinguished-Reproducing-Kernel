import Drk.Papers.NoFreeParameters.HamiltonianReturn

noncomputable section
open Matrix Drk.FPL.GlobalReturnSuccessor Drk.FPL.HamiltonianReturn

#print axioms hamiltonian_isHermitian
#print axioms actual_exponential_formula
#print axioms actual_exponential_return
#print axioms actual_exponential_cycle
#print axioms actual_hamiltonian_regenerated
#print axioms actual_successor_content
#print axioms fullHamiltonian_isHermitian
#print axioms full_exponential_formula
#print axioms actual_full_exponential_return
#print axioms actual_full_exponential_cycle

-- H is derived from the same actual generator; its Hermitian and exponential
-- properties are conclusions, with no separate H or quadratic input.
example (compact : Bool) (Index : Type*) (δ : ℂ) (ν : Vec)
    {s : State compact Index} (hs : Admitted compact Index δ ν s) :
    (hamiltonian (sharedReturn δ ν)).IsHermitian ∧
      NormedSpace.exp ((-Complex.I) • hamiltonian (sharedReturn δ ν)) =
        sharedReturn δ ν := by
  exact ⟨hamiltonian_isHermitian _ (Drk.FPL.KernelJetGenerator.tangentGenerator_skew _ _),
    actual_exponential_return compact Index δ ν hs⟩

-- Both signed kernel branches use the same H and actual section successor.
example (compact : Bool) (Index : Type*) (δ : ℂ) (ν : Vec)
    {s : State compact Index} (hs : Admitted compact Index δ ν s)
    (i : Index) (z : Vec) :
    (((proposal compact Index δ ν).successor s).content i : Section) z =
      (s.content i : Section)
        ((NormedSpace.exp ((-Complex.I) • hamiltonian (sharedReturn δ ν))).conjTranspose.mulVec z) :=
  actual_successor_content compact Index δ ν hs i z

-- The exponential half-turn equals the already calculated TWO full-carrier
-- evaluations, preserving the distinguished line rather than negating it.
example (compact : Bool) (Index : Type*) (δ : ℂ) (ν : Vec)
    {s : State compact Index} (hs : Admitted compact Index δ ν s) :
    NormedSpace.exp ((-(2 * Complex.I)) • fullHamiltonian (sharedReturn δ ν)) =
      fullCarrier δ ν * fullCarrier δ ν := by
  rw [(actual_full_exponential_cycle compact Index δ ν hs).1,
    Drk.FPL.SuccessiveReturnEvaluation.actual_two_full_carrier compact Index δ ν hs]

-- The full Hermitian matrix is derived from the same Q on both branches.
example (δ : ℂ) (ν : Vec) : (fullHamiltonian (sharedReturn δ ν)).IsHermitian :=
  fullHamiltonian_isHermitian _ (Drk.FPL.KernelJetGenerator.tangentGenerator_skew _ _)
