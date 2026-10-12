import Drk.Papers.NoFreeParameters.ActualPresentationNaturality
import Drk.Papers.NoFreeParameters.ActualPresentationOperator
import Drk.Papers.NoFreeParameters.ActualRelativeReturn
import Drk.Papers.NoFreeParameters.ActualStateTopology
import Drk.Papers.NoFreeParameters.GlobalReturnSelection
import Drk.Papers.NoFreeParameters.SymmetricGeneratorConnections

/-!
Supply actual evaluated naturality and actual-output comparison identities from
one reproductive construction. Nothing here supplies an arbitrary matrix F,
an assumed stage covariance, or continuity of unspecified presentation limits.
The full state topology and the matrix readout are explicitly calculated.

The curve compares returns of phase-varied inputs. It is neither the discrete
successor itself nor an assertion that phase variation is reproductive time.
The comparison velocity and the quarter-return matrix are distinct matrices.
This supplies the direct actual-readout interface for the implemented CH2/CP2
construction; it does not extend that construction to arbitrary dimensions.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualReproductiveSuppliers

open Matrix Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open GeneratedSectionPresentations ActualSuccessorCovariance
open ActualPresentationNaturality ActualRelativeReturn PhaseSectionCalculation
open scoped ActualStateTopology

/-- The relative readout retains the complete one-step return: multiplying
by its actual base return recovers the generator of the produced state.
This is not an identification of the comparison velocity with that return. -/
-- Review role: BRIDGE | ActualReproductiveSuppliers.matrixReadout_reconstructs_generator
theorem matrixReadout_reconstructs_generator {compact : Bool} {Index : Type*}
    (δ : ℂ) (hδ : ‖δ‖ = 1) (y : Kernel × State compact Index) :
    matrixReadout δ y * sharedReturn δ ![1, 0] = stateGenerator y.2 := by
  unfold matrixReadout
  rw [Matrix.mul_assoc, sharedReturn_unitary δ ![1, 0] hδ
    (by norm_num [Fin.sum_univ_two]), Matrix.mul_one]

private theorem product_adjoint_fixed {n : Type*} [Fintype n] [DecidableEq n]
    (U A B : Matrix n n ℂ) (hU : U.conjTranspose * U = 1)
    (hA : A = U * A * U.conjTranspose) (hB : B = U * B * U.conjTranspose) :
    A * B.conjTranspose = U * (A * B.conjTranspose) * U.conjTranspose := by
  have hBa : B.conjTranspose = U * B.conjTranspose * U.conjTranspose := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hB
  calc
    A * B.conjTranspose = (U * A * U.conjTranspose) *
        (U * B.conjTranspose * U.conjTranspose) := congrArg₂ (· * ·) hA hBa
    _ = U * A * (U.conjTranspose * U) * B.conjTranspose * U.conjTranspose := by noncomm_ring
    _ = U * (A * B.conjTranspose) * U.conjTranspose := by rw [hU]; simp [Matrix.mul_assoc]

/-- The SAME allowed presentation family supplies conjugation of the actual
relative readout. Both actual returns in the comparison are reconstructed from
their carried frames; covariance is not imposed on an external label map. -/
-- Review role: BRIDGE | ActualReproductiveSuppliers.relative_presentation_stage
theorem relative_presentation_stage (compact : Bool) (Index : Type*) (δ : ℂ)
    (hδ : ‖δ‖ = 1) (r : Index → ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (hanchor : U.mulVec (![1, 0] : Vec) = ![1, 0])
    (t : ℝ) (p q : Presentation (source compact Index δ r t)) (j : ℕ) :
    matrixReadout δ ((presentations compact Index).value (source compact Index δ r t) p j) =
      U * matrixReadout δ ((presentations compact Index).value
        (source compact Index δ r t) q j) * U.conjTranspose := by
  let s := source compact Index δ r t
  have hs : GluedAdmitted compact Index s := source_admitted compact Index δ hδ r t
  have hfix : transportState compact Index U s = s :=
    phaseAxisCandidate_fixed compact Index U hU hdet hanchor
      (Complex.exp ((t : ℂ) * Complex.I) * δ) r
  have hA : stateGenerator s = U * stateGenerator s * U.conjTranspose := by
    simpa only [hfix] using stateGenerator_transport U hU hs
  have hb := phaseAxisCandidate_admitted compact Index δ hδ r
  have hB : sharedReturn δ ![1, 0] = U * sharedReturn δ ![1, 0] * U.conjTranspose := by
    have hh := stateGenerator_transport U hU hb
    rw [phaseAxisCandidate_fixed compact Index U hU hdet hanchor δ r] at hh
    exact hh
  change generatorReadout ((presentations compact Index).value s p j) * _ =
    U * (generatorReadout ((presentations compact Index).value s q j) * _) * U.conjTranspose
  rw [generatorReadout_value hs, generatorReadout_value hs]
  exact product_adjoint_fixed U _ _ hU hA hB

/-- Feeding every produced state back into the same rule regenerates the
same comparison matrix. The full states and sections may evolve throughout. -/
-- Review role: BRIDGE | ActualReproductiveSuppliers.relative_readout_at_future_event
theorem relative_readout_at_future_event (compact : Bool) (Index : Type*) (δ : ℂ)
    (hδ : ‖δ‖ = 1) (r : Index → ℂ) (t : ℝ) (k : ℕ) :
    matrixReadout δ (KernelJetCarrier.kernel compact 3,
      ((gluedProposal compact Index).successor^[k + 1]) (source compact Index δ r t)) =
        comparison compact Index δ r t := by
  change stateGenerator _ * _ = stateGenerator _ * _
  rw [generatorReadout_orbit (source_admitted compact Index δ hδ r t) (k + 1)]
  exact congrArg (fun M => M * (sharedReturn δ ![1, 0]).conjTranspose)
    (glued_generator compact Index (source_admitted compact Index δ hδ r t)).symm

/-- A complete supplier certificate for the same actual presentations and
matrix readout. Admission of every varied input, exact output, differentiability,
nonzero quadratic, trace balance, phase transport, and evaluated naturality are
all conclusions. Only the carried unit phase and the indexed labels are inputs. -/
-- Review role: MAIN | ActualReproductiveSuppliers.actual_supplier_certificate
theorem actual_supplier_certificate (compact : Bool) (Index : Type*) (δ : ℂ)
    (hδ : ‖δ‖ = 1) (r : Index → ℂ) :
    DRK.Analytic.Realizes (presentations compact Index) atTop (gluedProposal compact Index) ∧
    Continuous (matrixReadout (compact := compact) (Index := Index) δ) ∧
    (∀ t, GluedAdmitted compact Index (source compact Index δ r t) ∧
      (gluedProposal compact Index).action (source compact Index δ r t) =
        some (actualOutput compact Index δ r t)) ∧
    comparison compact Index δ r 0 = 1 ∧
    HasDerivAt (comparison compact Index δ r) velocity 0 ∧
    velocity * velocity = -1 ∧ velocity.trace = 0 ∧
    (∀ t, (source compact Index δ r t).phase ≠ 0 ∧
      (actualOutput compact Index δ r t).2.phase =
        (comparison compact Index δ r t).det * (source compact Index δ r t).phase ∧
      (actualOutput compact Index δ r t).2.phase = (source compact Index δ r t).phase) ∧
    (∀ (U : Matrix (Fin 2) (Fin 2) ℂ), U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (![1, 0] : Vec) = ![1, 0] →
      ∀ (t : ℝ) (p q : Presentation (source compact Index δ r t)) (j : ℕ),
        matrixReadout δ ((presentations compact Index).value (source compact Index δ r t) p j) =
          U * matrixReadout δ ((presentations compact Index).value
            (source compact Index δ r t) q j) * U.conjTranspose) := by
  refine ⟨presentations_realize compact Index, matrixReadout_continuous δ,
    fun t => ⟨source_admitted compact Index δ hδ r t, actual_output compact Index δ r t⟩,
    comparison_zero compact Index δ hδ r, comparison_hasDerivAt_zero compact Index δ hδ r,
    velocity_algebra.2.1, velocity_trace_zero compact Index δ hδ r, ?_, ?_⟩
  · intro t
    exact ⟨source_phase_ne_zero compact Index δ hδ r t,
      actual_phase_transport compact Index δ hδ r t, rfl⟩
  · intro U hU hd ha t p q j
    exact relative_presentation_stage compact Index δ hδ r U hU hd ha t p q j

/-- Every proposal realizing THESE generated presentations has the same
regenerated quarter return at every event of its own history. Its scalar
square, trace balance, stabilizer covariance, and indexed content action all
refer to that one matrix. The square is supplied through the same
dimension-variable constructor's actual-kernel / backwards-return bridge.
The whole states and sections may evolve. This
certificate is for the implemented Fin 2 construction with either kernel
sign; it does not identify its quarter return with the relative velocity or
assert an arbitrary-dimensional presentation supplier. -/
-- Review role: MAIN | ActualReproductiveSuppliers.realized_recursive_return_certificate
theorem realized_recursive_return_certificate (compact : Bool) (Index : Type*)
    (P : DRK.ClosureProposal Kernel (State compact Index))
    (hreal : DRK.Analytic.Realizes (presentations compact Index) atTop P)
    (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ) (k : ℕ) :
    let s := (P.successor^[k]) (phaseAxisCandidate compact Index δ r)
    let Q := stateGenerator s
    Q = sharedReturn δ ![1, 0] ∧
    Q * Q = -1 ∧ Q.trace = 0 ∧
    (∀ (U : Matrix (Fin 2) (Fin 2) ℂ), U.conjTranspose * U = 1 →
      U.det = 1 → U.mulVec (![1, 0] : Vec) = ![1, 0] →
      U * Q * U.conjTranspose = Q) ∧
    (∀ i : Index, ((P.successor s).content i : Section) =
      KernelSectionTransport.pullback Q (s.content i : Section)) := by
  dsimp only
  have hsuccessor : P.successor = (gluedProposal compact Index).successor :=
    funext (ActualPresentationOperator.successor_of_generated_limits P hreal)
  have hs := phaseAxisCandidate_admitted compact Index δ hδ r
  have hgen : stateGenerator ((P.successor^[k])
      (phaseAxisCandidate compact Index δ r)) = sharedReturn δ ![1, 0] := by
    rw [hsuccessor, generatorReadout_orbit hs k]
    rfl
  refine ⟨hgen, ?_, ?_, ?_, ?_⟩
  · rw [hgen]
    obtain ⟨D, B⟩ := GlobalReturnSelection.ch2_branch compact Index δ ![1, 0] hδ
      (by norm_num [Fin.sum_univ_two])
    exact GlobalReturnSelection.quadratic_of_reproductive_branch compact 2
      ![1, 0] (CarriedAnchorFrame.companion δ ![1, 0]) State.kernelIn ValidFrame
      (step compact Index δ ![1, 0]) D B
  · rw [hgen, coordinate_phase_return]
    simp [Matrix.trace, Fin.sum_univ_two]
  · intro U hU hdet hanchor
    rw [hgen]
    have hcov := stateGenerator_transport U hU hs
    rw [phaseAxisCandidate_fixed compact Index U hU hdet hanchor δ r] at hcov
    exact hcov.symm
  · intro i
    exact ActualPresentationOperator.actual_content_pullback P hreal _ i

end Drk.FPL.ActualReproductiveSuppliers
