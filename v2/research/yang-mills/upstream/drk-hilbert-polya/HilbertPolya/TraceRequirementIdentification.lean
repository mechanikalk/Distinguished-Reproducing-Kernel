import HilbertPolya.ShiftedNumberMatching
import Drk.Papers.NoFreeParameters.HamiltonianReturn

/-!
Identify the trace requirements on one and the same actual compact packet.
Its generated finite return has trace zero, and so does its already defined
self-adjoint Hamiltonian. The exact complex-power number readout at exponent
two instead has trace five on these same five retained sections. All four
reproductive links and the full Specification hold for this packet.

These statements compare the existing objects without modifying admission,
the return, the readout, or the finite section carrier. They make no assertion
about an infinite trace, analytic continuation, or a Riemann zero.
-/

noncomputable section
namespace HilbertPolya.TraceRequirementIdentification

open Matrix
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.ReproductiveSpecificationSymmetry Drk.FPL.HamiltonianReturn
open HilbertPolya.ShiftedNumberMatching HilbertPolya.NativeCoherentMatching
open HilbertPolya.NativeReturnResolvent HilbertPolya.FourSlotHistory

theorem compactPacket_admitted : GluedAdmitted true (Fin 5) compactPacket := by
  refine ⟨rfl, ?_, ?_⟩
  · norm_num [compactPacket]
  · norm_num [compactPacket, Fin.sum_univ_two]

/-- This is the generator used by `packetSection_return`, not a separately
chosen traceless operator. -/
theorem compactPacket_generator :
    stateGenerator compactPacket = !![0, 1; -1, 0] := seed_generator true

theorem compactPacket_generator_trace :
    (stateGenerator compactPacket).trace = 0 := by
  rw [compactPacket_generator]
  norm_num [Matrix.trace, Fin.sum_univ_two]

/-- The legitimate trace connection: the existing Hamiltonian is a scalar
multiple of this SAME skew generator, hence is traceless and Hermitian. -/
theorem compactPacket_hamiltonian :
    (hamiltonian (stateGenerator compactPacket)).IsHermitian ∧
      (hamiltonian (stateGenerator compactPacket)).trace = 0 := by
  constructor
  · apply hamiltonian_isHermitian
    rw [compactPacket_generator]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply]
  · rw [compactPacket_generator]
    simp [hamiltonian, Matrix.trace, Fin.sum_univ_two]

/-- Evaluating the pre-existing complex-power readout at two gives the
inverse squared positive number weights, with no trace hypothesis. -/
theorem packetReadout_two :
    packetReadout 2 = Matrix.diagonal ![(4 : ℂ), 1/4, 1/4, 1/4, 1/4] := by
  norm_num [packetReadout, Complex.cpow_neg, Complex.cpow_ofNat]

theorem packetReadout_two_trace_det :
    (packetReadout 2).trace = 5 ∧ (packetReadout 2).det = 1/64 ∧
      (packetReadout 2).det ≠ 0 := by
  rw [packetReadout_two]
  norm_num [Matrix.trace, Matrix.det_diagonal, Fin.sum_univ_succ, Fin.prod_univ_succ]

/-- Every retained section satisfies the full simultaneous four-link
matching, while the inverse-square readout has nonzero trace. -/
theorem compactPacket_four_component_matching (c : Fin 5 → ℂ) :
    advance (returnOperator compactPacket)
      (history (returnOperator compactPacket) (packetSection c)) =
        history (returnOperator compactPacket) (packetSection c) :=
  actual_history_fixed compactPacket compactPacket_admitted (packetSection c)

/-- The inverse-square weights act on the literal sections of the same
packet and commute with its actual return. -/
theorem packetReadout_two_on_actual_sections (c : Fin 5 → ℂ) :
    returnOperator compactPacket (packetSection ((packetReadout 2).mulVec c)) =
      packetSection ((packetReadout 2).mulVec (packetReturn c)) :=
  packetReadout_return 2 c

/-- No extra premise: full specification, traceless generator, Hermitian
traceless Hamiltonian, nonzero readout trace, and exact four-link matching
hold together on the same actual packet. -/
theorem same_packet_trace_requirements :
    Specification compactPacket
      (gluedKernel true (Fin 5) compactPacket,
        (gluedProposal true (Fin 5)).successor compactPacket) ∧
    (stateGenerator compactPacket).trace = 0 ∧
    (hamiltonian (stateGenerator compactPacket)).IsHermitian ∧
    (hamiltonian (stateGenerator compactPacket)).trace = 0 ∧
    (packetReadout 2).trace = 5 ∧
    (packetReadout 2).det ≠ 0 ∧
    ∀ c : Fin 5 → ℂ,
      advance (returnOperator compactPacket)
        (history (returnOperator compactPacket) (packetSection c)) =
          history (returnOperator compactPacket) (packetSection c) := by
  exact ⟨compactPacket_specification, compactPacket_generator_trace,
    compactPacket_hamiltonian.1, compactPacket_hamiltonian.2,
    packetReadout_two_trace_det.1, packetReadout_two_trace_det.2.2,
    compactPacket_four_component_matching⟩

/-- The proposed trace implication is false for these already identified
operators on an actual full-specification packet. -/
theorem generator_trace_does_not_force_readout_trace :
    ¬ ((stateGenerator compactPacket).trace = 0 → (packetReadout 2).trace = 0) := by
  intro h
  have hz := h compactPacket_generator_trace
  rw [packetReadout_two_trace_det.1] at hz
  norm_num at hz

end HilbertPolya.TraceRequirementIdentification
