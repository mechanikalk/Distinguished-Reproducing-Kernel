import Drk.Papers.NoFreeParameters.ActualReturnJetCoverage
import Drk.Papers.NoFreeParameters.ActualReproductiveSuppliers
import Drk.Papers.NoFreeParameters.ConstructedUniqueness
import Drk.Papers.NoFreeParameters.PairReturnTransversality

/-!
Connect the existing calculated suppliers, rather than requesting their
identification again. Every event of the dimension-variable constructor
supplies the finite actual-output jet law. Every history realizing the
implemented generated presentations supplies the same regenerated pair,
trace balance, unit anchor, and whole output without a new action equation.

The implemented return is also the balanced H1-H2 return in its calculated
carried coordinates. A normalized balanced seed and the already proved
unique frame change identify that conjugacy, including the actual matrix
exponential. This concerns the complete implemented complex family, with
both kernel signs. It does not infer a dimension lower bound from a theorem
whose signature already assumes that lower bound.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.RecursiveComplexCoverage

open Drk.DRK Filter Topology Matrix KernelJetCarrier CommutatorSelection
open GlobalReturnSuccessor IntrinsicPhaseSuccessor CarriedAnchorFrame
open GeneratedSectionPresentations ActualPresentationOperator ActualPresentationNaturality
open ActualReturnJetCoverage CarriedFrameEquivalence
open scoped ActualStateTopology Matrix.Norms.Operator

/-- An actual history of the arbitrary-dimensional constructor supplies its
probe calculation at every event; no presentation calculation is requested. -/
-- Review role: BRIDGE | RecursiveComplexCoverage.constructed_recursive_basis_jets
theorem constructed_recursive_basis_jets
    (compact : Bool) (m : ℕ) {S : Type*} [Zero S]
    (u v : GlobalReturnSelection.Coordinate m)
    (kernelIn : S → GlobalReturnSelection.Kernel m)
    (extra : S → Prop) (next : S → S)
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    (B : D.ReproductiveBranch) {s : S} (hs : D.admitted s) (n : ℕ) :
    let p := GlobalReturnSelection.proposal compact m u v kernelIn extra next
    let x := (p.successor^[n]) s
    BasisJetLaw m (m + 1) (tangentGenerator u v)
      (GlobalReturnSelection.returnedKernel m u v kernelIn x) ∧
      p.action x = some (kernel compact (m + 1), (p.successor^[n + 1]) s) := by
  dsimp only
  have hn := RecursiveResponse.orbit_admitted
    (GlobalReturnSelection.proposal compact m u v kernelIn extra next) D B hs n
  exact ⟨constructed_output_basis_jets compact m u v kernelIn (D.carries hn).1,
    RecursiveResponse.orbit_output _ D B hs n⟩

/-- In arbitrary dimension, select m=2 BEFORE applying the transverse-marker
theorem. The constructor's actual branch supplies its quadratic; its unit
anchor and same-generator trace exclude zero and one. The existing allowed
presentation calculation then identifies the actual produced marker. There
is no m≥2 premise, and marker transversality is not used to derive one. -/
-- Review role: MAIN | RecursiveComplexCoverage.actual_decoded_noncollinear_of_unit_trace_branch
theorem actual_decoded_noncollinear_of_unit_trace_branch
    (compact : Bool) (m : ℕ) (u v : GlobalReturnSelection.Coordinate m)
    {S I : Type*} (kernelIn : S → GlobalReturnSelection.Kernel m)
    (extra : S → Prop) (next : S → S)
    [TopologicalSpace (GlobalReturnSelection.Kernel m × S)]
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    (B : D.ReproductiveBranch)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0)
    (A : Analytic.Presentations S (GlobalReturnSelection.Kernel m × S) I)
    (l : Filter I) [NeBot l]
    (hreal : Analytic.Realizes A l
      (GlobalReturnSelection.proposal compact m u v kernelIn extra next))
    (s : S)
    (readout : GlobalReturnSelection.Kernel m × S → ((Fin m → ℂ) → ℂ))
    (hreadout : Continuous readout) (q : A.presentation s) (r : ℂ) (hr : r ≠ 0)
    (e : I → SectionPresentationTransport.Expansion compact (m + 1)
      (kernelSection compact (m + 1) (r • u)))
    (hcalc : ∀ᶠ j in l, readout (A.value s q j) =
      SectionPresentationTransport.evaluate compact (m + 1) (tangentGenerator u v)
        (kernelSection compact (m + 1) (r • u)) (e j)) :
    m = 2 ∧ ¬ ∃ lam : ℂ, SectionFrameReconstruction.labelFromSection (m + 1)
      (readout (GlobalReturnSelection.returnedKernel m u v kernelIn s, next s)) =
        lam • u := by
  obtain ⟨p, hp⟩ := B.nonempty
  have hdim := ActualGeneratedCarrier.dimension_two_of_admitted_state_of_trace
    compact m u v kernelIn extra next D hp hu htrace
  refine ⟨hdim, ?_⟩
  exact PairReturnTransversality.actual_decoded_noncollinear_of_reproductive_branch
    compact m u v kernelIn extra next D B (by omega)
    A l hreal s readout hreadout q r hr e hcalc

/-- The existing glued action computes precisely the pair used in the finite
jet bridge. Its carriage, not a new output-derivative premise, supplies this. -/
-- Review role: BRIDGE | RecursiveComplexCoverage.glued_output_basis_jets
theorem glued_output_basis_jets {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    BasisJetLaw 2 3 (stateGenerator s) (gluedKernel compact Index s) :=
  constructed_output_basis_jets compact 2 s.direction
    (companion s.phase s.direction) State.kernelIn hs.1

/-- A proposal realizing the existing generated presentations has the same
complete actual output, not only the same successor readout. -/
-- Review role: BRIDGE | RecursiveComplexCoverage.actual_output_of_generated_limits
theorem actual_output_of_generated_limits (compact : Bool) (Index : Type*)
    (P : ClosureProposal Kernel (State compact Index))
    (hreal : Analytic.Realizes (presentations compact Index) atTop P)
    (s : State compact Index) :
    P.action s = some (gluedKernel compact Index s, P.successor s) := by
  rw [successor_of_generated_limits P hreal]
  exact (hreal _ _).mpr ((presentations_realize compact Index _ _).mp rfl)

/-- Prior production identifies P's maintained kernel with the literal
kernel field of its admitted state. Generated presentations supply equality
of the first output and that same successor field, including at predecessors.
Thus no separate P.kernel identification is needed for an admitted state. -/
-- Review role: BRIDGE | RecursiveComplexCoverage.maintained_kernel_of_realized_prior
theorem maintained_kernel_of_realized_prior (compact : Bool) (Index : Type*)
    (P : ClosureProposal Kernel (State compact Index))
    (hreal : Analytic.Realizes (presentations compact Index) atTop P)
    (D : P.AdmittedDomain) {s : State compact Index} (hs : D.admitted s) :
    P.kernel = s.kernelIn := by
  obtain ⟨p, _, hout⟩ := D.prior hs
  have he := Option.some.inj
    (hout.symm.trans (actual_output_of_generated_limits compact Index P hreal p))
  have hk := congrArg Prod.fst he
  have hs' := congrArg Prod.snd he
  calc
    P.kernel = gluedKernel compact Index p := hk
    _ = (P.successor p).kernelIn := by
      rw [successor_of_generated_limits P hreal]
      rfl
    _ = s.kernelIn := congrArg State.kernelIn hs'.symm

/-- All data requested by the finite jet endpoint are calculated at every
event of this proposal's own history. The regenerated generator is the same
one retained from the initial state; the complete produced state also agrees. -/
-- Review role: MAIN | RecursiveComplexCoverage.realized_recursive_jet_certificate
theorem realized_recursive_jet_certificate (compact : Bool) (Index : Type*)
    (P : ClosureProposal Kernel (State compact Index))
    (hreal : Analytic.Realizes (presentations compact Index) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (n : ℕ) :
    let x := (P.successor^[n]) s
    P.action x = some (kernel compact 3, (P.successor^[n + 1]) s) ∧
      BasisJetLaw 2 3 (stateGenerator x) (gluedKernel compact Index x) ∧
      (∑ i, Complex.normSq (x.direction i) = 1) ∧
      (stateGenerator x).trace = 0 ∧
      stateGenerator x = stateGenerator s ∧
      stateGenerator x * stateGenerator x = -1 := by
  dsimp only
  have hsucc : P.successor = (gluedProposal compact Index).successor :=
    funext (successor_of_generated_limits P hreal)
  have hn : GluedAdmitted compact Index ((P.successor^[n]) s) := by
    rw [hsucc]
    exact RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs n
  have hout := actual_output_of_generated_limits compact Index P hreal ((P.successor^[n]) s)
  have hk : gluedKernel compact Index ((P.successor^[n]) s) = kernel compact 3 :=
    exact_kernel_return compact Index _ _ hn.2.1 hn.2.2 (own_sector compact Index hn)
  refine ⟨?_, glued_output_basis_jets hn, hn.2.2, ?_, ?_, ?_⟩
  · simpa only [hk, Function.iterate_succ_apply'] using hout
  · change (tangentGenerator _ (companion _ _)).trace = 0
    rw [tangentGenerator_eq_pairBlock, pairBlock_trace]
  · rw [hsucc]
    exact generatorReadout_orbit hs n
  · have hjets := glued_output_basis_jets hn
    have hu := unitary_of_exact_basis_jets compact 2 3 (by norm_num) _ _ hk hjets
    change (tangentGenerator _ _) * (tangentGenerator _ _) = -1
    change (tangentGenerator _ _).conjTranspose * tangentGenerator _ _ = 1 at hu
    rw [KernelJetGenerator.tangentGenerator_skew, neg_mul] at hu
    simpa using congrArg Neg.neg hu

/-- The new finite-jet endpoint is now fed by existing suppliers for the
SAME proposal, maintained kernel, and admitted recursive history. The kernel
identity follows from prior production; the probe and trace laws are computed.
Only existing presentation realization, a branch, and its carried input occur
as premises. No action, quadratic, trace, or jet identity is supplied. -/
-- Review role: MAIN | RecursiveComplexCoverage.realized_admitted_recursive_certificate
theorem realized_admitted_recursive_certificate (compact : Bool) (Index : Type*)
    (P : ClosureProposal Kernel (State compact Index))
    (hreal : Analytic.Realizes (presentations compact Index) atTop P)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {s : State compact Index} (hs : D.admitted s)
    (hcarry : GluedAdmitted compact Index s) (n : ℕ) :
    let x := (P.successor^[n]) s
    P.kernel = kernel compact 3 ∧
      D.Transition x ((P.successor^[n + 1]) s) ∧
      BasisJetLaw 2 3 (stateGenerator x) P.kernel ∧
      (∑ i, Complex.normSq (x.direction i) = 1) ∧
      (stateGenerator x).trace = 0 ∧
      stateGenerator x * stateGenerator x = (-1 : ℂ) • 1 := by
  dsimp only
  have hK : P.kernel = kernel compact 3 :=
    (maintained_kernel_of_realized_prior compact Index P hreal D hs).trans hcarry.1
  have hc := realized_recursive_jet_certificate compact Index P hreal hcarry n
  have ht : D.Transition ((P.successor^[n]) s) ((P.successor^[n + 1]) s) :=
    ⟨RecursiveResponse.orbit_admitted P D B hs n,
      RecursiveResponse.orbit_output P D B hs n,
      RecursiveResponse.orbit_admitted P D B hs (n + 1)⟩
  have hout := actual_output_of_generated_limits compact Index P hreal ((P.successor^[n]) s)
  have hk : gluedKernel compact Index ((P.successor^[n]) s) = P.kernel :=
    congrArg Prod.fst (Option.some.inj (hout.symm.trans ht.2.1))
  refine ⟨hK, ht, hk ▸ hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_⟩
  exact quadratic_of_actual_output_basis_jets compact 2 P hK
    ((P.successor^[n]) s).direction
    (companion ((P.successor^[n]) s).phase ((P.successor^[n]) s).direction)
    hout ht.2.1 hc.2.1

/-- The independently specified complete recursive rule supplies these same
finite probes for its actual returned-kernel history. The specification's
existing whole-output uniqueness removes any separate formula for the action. -/
-- Review role: BRIDGE | RecursiveComplexCoverage.specified_history_basis_jets
theorem specified_history_basis_jets {compact : Bool} {Index : Type*}
    (history : ℕ → State compact Index) (returned : ℕ → Kernel)
    (hstep : ∀ n, ReproductiveSpecificationSymmetry.Specification
      (history n) (returned n, history (n + 1))) (n : ℕ) :
    returned n = kernel compact 3 ∧
      BasisJetLaw 2 3 (stateGenerator (history n)) (returned n) ∧
      stateGenerator (history n) = stateGenerator (history 0) := by
  have he := ReproductiveSpecificationSymmetry.output_unique (hstep n)
    (ReproductiveSpecificationSymmetry.actual_output_satisfies (hstep n).1)
  have hk : returned n = gluedKernel compact Index (history n) := congrArg Prod.fst he
  refine ⟨(ConstructedUniqueness.history_kernel_and_admission history returned hstep n).1,
    hk.symm ▸ glued_output_basis_jets (hstep n).1, ?_⟩
  rw [ConstructedUniqueness.history_eq_iterates history returned rfl hstep n]
  exact generatorReadout_orbit (hstep 0).1 n

/-- A normalized version of the already identified balanced commutator pair. -/
-- Review role: SUPPORT | RecursiveComplexCoverage.balancedAnchor
def balancedAnchor : Vec := ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]

-- Review role: SUPPORT | RecursiveComplexCoverage.balancedAnchor_unit
theorem balancedAnchor_unit : ∑ i, Complex.normSq (balancedAnchor i) = 1 := by
  norm_num [balancedAnchor, Fin.sum_univ_two, map_inv, Complex.normSq_ofReal,
    ← sq, Real.sq_sqrt]

/-- The same balanced matrix is an actual shared return with a unit carried
anchor and unit determinant phase. It is not an external generator label. -/
-- Review role: BRIDGE | RecursiveComplexCoverage.balanced_is_actual_shared_return
theorem balanced_is_actual_shared_return :
    sharedReturn Complex.I balancedAnchor = CH2BalancedReturn.balancedGenerator := by
  have hr : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [sharedReturn, tangentGenerator_eq_pairBlock]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairBlock, companion, balancedAnchor, CH2BalancedReturn.balancedGenerator] <;>
      ring_nf <;> norm_num [hr] <;> ring

/-- The coordinate change is calculated from the actual carried frame. -/
-- Review role: SUPPORT | RecursiveComplexCoverage.balancedCoordinates
def balancedCoordinates {compact : Bool} {Index : Type*} (s : State compact Index) :=
  coordinateChange Complex.I balancedAnchor s.phase s.direction

/-- Every implemented actual return is the balanced H1-H2 return in its
calculated unitary frame. No generator-identification hypothesis is supplied. -/
-- Review role: MAIN | RecursiveComplexCoverage.actual_generator_is_balanced
theorem actual_generator_is_balanced {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    (balancedCoordinates s).conjTranspose * balancedCoordinates s = 1 ∧
      stateGenerator s = balancedCoordinates s * CH2BalancedReturn.balancedGenerator *
        (balancedCoordinates s).conjTranspose := by
  refine ⟨coordinateChange_unitary (by simp) balancedAnchor_unit hs.2.1 hs.2.2, ?_⟩
  change sharedReturn s.phase s.direction = _
  simpa only [balanced_is_actual_shared_return] using
    (sharedReturn_coordinateChange (δ := Complex.I) (u := balancedAnchor)
      (by simp) balancedAnchor_unit hs.2.1 hs.2.2)

/-- The existing H1-H2 Lie action is the actual regenerated tangent action
in the computed balanced coordinates, for every admitted carried frame. -/
-- Review role: BRIDGE | RecursiveComplexCoverage.actual_balanced_tangent_action
theorem actual_balanced_tangent_action {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (x : CH2LieCommutators.Tangent) :
    ⁅CH2LieCommutators.H1 - CH2LieCommutators.H2, CH2LieCommutators.X x⁆ =
      CH2LieCommutators.X ((balancedCoordinates s).conjTranspose.mulVec
        ((stateGenerator s).mulVec ((balancedCoordinates s).mulVec x))) := by
  have h := actual_generator_is_balanced hs
  have hm : (balancedCoordinates s).conjTranspose * stateGenerator s *
      balancedCoordinates s = CH2BalancedReturn.balancedGenerator := by
    rw [h.2]
    calc
      _ = ((balancedCoordinates s).conjTranspose * balancedCoordinates s) *
          CH2BalancedReturn.balancedGenerator *
          ((balancedCoordinates s).conjTranspose * balancedCoordinates s) := by
            noncomm_ring
      _ = _ := by rw [h.1, one_mul, mul_one]
  rw [CH2BalancedReturn.balanced_tangent_action]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hm]

/-- The actual matrix exponential is the same balanced Euler flow under
that calculated frame change, throughout the existing recursive history. -/
-- Review role: MAIN | RecursiveComplexCoverage.actual_flow_is_balanced
theorem actual_flow_is_balanced {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (t : ℝ) :
    NormedSpace.exp (t • stateGenerator s) =
      balancedCoordinates s * NormedSpace.exp (t • CH2BalancedReturn.balancedGenerator) *
        (balancedCoordinates s).conjTranspose := by
  have hU := actual_generator_is_balanced hs
  have hquad : stateGenerator s * stateGenerator s = -1 :=
    tangentGenerator_square hs.2.1 hs.2.2
  have he := ConjunctiveReturn.exponential_formula (stateGenerator s) (w := 1)
    (by norm_num) (by simpa using hquad) t
  simp only [ConjunctiveReturn.normalized, inv_one, one_smul, mul_one] at he
  rw [he, CH2BalancedReturn.balanced_exp_formula, hU.2]
  have hUU := mul_eq_one_comm.mp hU.1
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    Matrix.mul_assoc, hUU]
  ext i j
  simp [Complex.real_smul]

/-- The SAME initial calculated frame intertwines the balanced return and
flow at every event of a proposal realizing the generated presentations. -/
-- Review role: MAIN | RecursiveComplexCoverage.realized_recursive_balanced_certificate
theorem realized_recursive_balanced_certificate (compact : Bool) (Index : Type*)
    (P : ClosureProposal Kernel (State compact Index))
    (hreal : Analytic.Realizes (presentations compact Index) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (n : ℕ) (t : ℝ) :
    let Q := stateGenerator ((P.successor^[n]) s)
    Q = balancedCoordinates s * CH2BalancedReturn.balancedGenerator *
        (balancedCoordinates s).conjTranspose ∧
      NormedSpace.exp (t • Q) = balancedCoordinates s *
        NormedSpace.exp (t • CH2BalancedReturn.balancedGenerator) *
        (balancedCoordinates s).conjTranspose := by
  dsimp only
  have hgen := (realized_recursive_jet_certificate compact Index P hreal hs n).2.2.2.2.1
  rw [hgen]
  exact ⟨(actual_generator_is_balanced hs).2, actual_flow_is_balanced hs t⟩

end Drk.FPL.RecursiveComplexCoverage
