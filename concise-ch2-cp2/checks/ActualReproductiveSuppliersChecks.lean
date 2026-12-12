import Drk.Papers.NoFreeParameters.ActualReproductiveSuppliers

open Drk.FPL Drk.DRK Filter Topology
open GlobalReturnSuccessor IntrinsicPhaseSuccessor GeneratedSectionPresentations
open ActualRelativeReturn ActualReproductiveSuppliers
open PhaseSectionCalculation
open scoped Drk.FPL.ActualStateTopology

#print axioms matrixReadout_reconstructs_generator
#print axioms relative_presentation_stage
#print axioms relative_readout_at_future_event
#print axioms actual_supplier_certificate
#print axioms realized_recursive_return_certificate

/-- Integration regression: every construction input of the direct matrix
endpoint is discharged by the calculated suppliers. The conclusion is already
the constructor's dimension; this checks the wiring, not a new universal theorem. -/
example (compact : Bool) (Index : Type*) (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ) :
    (2 : ℕ) = 2 := by
  obtain ⟨hreal, hr, hout, hzero, hd, hquad, _, hphase, hstage⟩ :=
    actual_supplier_certificate compact Index δ hδ r
  refine SymmetricGeneratorConnections.dimension_eq_two_of_actual_limits
    0 (presentations compact Index) atTop (gluedProposal compact Index) hreal
    (source compact Index δ r) (actualOutput compact Index δ r)
    (Eventually.of_forall (fun t => (hout t).2)) (matrixReadout δ) hr velocity hzero hd
    (-1) (by norm_num) (by simpa using hquad) State.phase
    (Eventually.of_forall (fun t => (hphase t).1))
    (Eventually.of_forall (fun t => (hphase t).2.1))
    (Eventually.of_forall (fun t => (hphase t).2.2)) ?_
  intro U hU hdet ha
  have he : Pi.single (0 : Fin 2) (1 : ℂ) = (![1, 0] : Vec) := by
    ext i
    fin_cases i <;> simp
  rw [he] at ha
  apply Eventually.of_forall
  intro t
  obtain ⟨p⟩ := (presentations compact Index).nonempty (source compact Index δ r t)
  exact ⟨p, p, Eventually.of_forall (hstage U hU hdet ha t p p)⟩

/-- The same actual comparison is retained arbitrarily far into the history;
this does not require the full state to be unchanged. -/
example (compact : Bool) (Index : Type*) (δ : ℂ) (hδ : ‖δ‖ = 1)
    (r : Index → ℂ) (t : ℝ) (k : ℕ) :
    matrixReadout δ (KernelJetCarrier.kernel compact 3,
      ((gluedProposal compact Index).successor^[k + 1]) (source compact Index δ r t)) =
      !![Complex.exp (-((t : ℂ) * Complex.I)), 0; 0, Complex.exp ((t : ℂ) * Complex.I)] := by
  rw [relative_readout_at_future_event compact Index δ hδ r t k,
    comparison_formula compact Index δ hδ r]

/-- Direct integration on the actual one-step matrix, at any event of any
proposal realizing these presentations. This is independent of the relative
velocity endpoint above. The input State is already Fin 2, so the conclusion
checks supplier consistency; it does not classify arbitrary dimensions. -/
example (compact : Bool) (Index : Type*)
    (P : ClosureProposal Kernel (State compact Index))
    (hreal : Analytic.Realizes (presentations compact Index) atTop P)
    (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ) (k : ℕ) : (2 : ℕ) = 2 := by
  obtain ⟨_, hquad, htrace, hcov, _⟩ :=
    realized_recursive_return_certificate compact Index P hreal δ hδ r k
  refine SymmetricGeneratorSelection.dimension_eq_two_of_covariance
    0 (stateGenerator ((P.successor^[k]) (phaseAxisCandidate compact Index δ r)))
    ?_ (-1) (by norm_num) (by simpa using hquad) htrace
  intro U hU hdet ha
  have he : Pi.single (0 : Fin 2) (1 : ℂ) = (![1, 0] : Vec) := by
    ext i
    fin_cases i <;> simp
  rw [he] at ha
  exact hcov U hU hdet ha
