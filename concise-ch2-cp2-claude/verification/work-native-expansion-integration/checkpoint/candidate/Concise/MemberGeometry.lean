import Concise.Geometry
import Concise.SolutionMembership

/-!
The geometric solution and its internal arithmetic certificates use the same
whole-state rule and maintained kernel. These bridges identify their actual
outputs and histories; they do not encode arbitrary geometric Lean proofs as
TraceProof arithmetic certificates or equate the two signed section carriers.
-/

noncomputable section

namespace Concise.MemberGeometry

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Concise.SolutionMembership

/-- The accepted packet belongs to the geometric rule's original admitted
subtype. Admission is derived from membership, not added as an argument. -/
def packetInput {compact : Bool} {s : (datum compact).State} {ρ : ℕ → ℕ}
    {q : ℕ} {φ : NFormula} (h : ProofMember s ρ q φ) :
    {t : (executionDatum compact).State //
      Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact (ℕ ⊕ ℕ) t} :=
  ⟨traceCertificatePacket s ρ q φ,
    ((executionDatum compact).admissible_iff _).1
      ((reproductiveStoredFormulaHolds_iff_admissible _).1 (SolutionMembership.proofMember_reproduces h)).1⟩

/-- The certified geometric solution computes exactly the packet's Logicality
kernel and full successor, including the same source and certificate code. -/
theorem packet_output {compact : Bool} {s : (datum compact).State} {ρ : ℕ → ℕ}
    {q : ℕ} {φ : NFormula} (h : ProofMember s ρ q φ) :
    ((Geometry.solution (ℕ ⊕ ℕ)).val.1 compact,
      (Geometry.solution (ℕ ⊕ ℕ)).val.2 compact (packetInput h)) =
      ((executionDatum compact).basis,
        traceCertificatePacket ((datum compact).successor s) ρ q φ) := by
  change ((executionDatum compact).basis,
    (executionDatum compact).successor (traceCertificatePacket s ρ q φ)) = _
  exact congrArg (fun t => ((executionDatum compact).basis, t))
    (successor_formulaPacket s (fun | 0 => q | j + 1 => ρ j) φ)

/-- The output of that geometric rule is the actual full reproductive event,
not merely a matching arithmetic readout. -/
theorem packet_event {compact : Bool} {s : (datum compact).State} {ρ : ℕ → ℕ}
    {q : ℕ} {φ : NFormula} (h : ProofMember s ρ q φ) :
    (executionDatum compact).Event (traceCertificatePacket s ρ q φ)
      ((Geometry.solution (ℕ ⊕ ℕ)).val.2 compact (packetInput h)) :=
  ((Geometry.solution (ℕ ⊕ ℕ)).property.specified compact).2 (packetInput h)

/-- The Logicality orbit is a complete history of the geometric solution,
returning precisely its signed kernel at every event. -/
theorem packet_history {compact : Bool} {s : (datum compact).State} {ρ : ℕ → ℕ}
    {q : ℕ} {φ : NFormula} (h : ProofMember s ρ q φ) :
    Geometry.History (traceCertificatePacket s ρ q φ)
      ((fun n => (executionDatum compact).orbit n (traceCertificatePacket s ρ q φ)),
        fun _ => (Geometry.solution (ℕ ⊕ ℕ)).val.1 compact) :=
  ⟨rfl, fun n => (proofMember_history h n).2.1⟩

/-- Every complete geometric history from this packet is that same orbit,
including its returned-kernel history. -/
theorem packet_history_identification {compact : Bool} {s : (datum compact).State}
    {ρ : ℕ → ℕ} {q : ℕ} {φ : NFormula} (h : ProofMember s ρ q φ)
    (history : (ℕ → (executionDatum compact).State) ×
      (ℕ → Drk.FPL.GlobalReturnSuccessor.Kernel))
    (hh : Geometry.History (traceCertificatePacket s ρ q φ) history) :
    history =
      ((fun n => (executionDatum compact).orbit n (traceCertificatePacket s ρ q φ)),
        fun _ => (Geometry.solution (ℕ ⊕ ℕ)).val.1 compact) := by
  obtain ⟨_, _, hu⟩ := (Geometry.solution (ℕ ⊕ ℕ)).property.history compact
    (traceCertificatePacket s ρ q φ) (packetInput h).property
  exact (hu history hh).trans (hu _ (packet_history h)).symm

/-- Consequently the entire original source, actual formula and certificate,
and every valuation entry persist in every geometric history of the packet. -/
theorem geometric_history_persistence {compact : Bool} {s : (datum compact).State}
    {ρ : ℕ → ℕ} {q : ℕ} {φ : NFormula} (h : ProofMember s ρ q φ)
    (history : (ℕ → (executionDatum compact).State) ×
      (ℕ → Drk.FPL.GlobalReturnSuccessor.Kernel))
    (hh : Geometry.History (traceCertificatePacket s ρ q φ) history) (n : ℕ) :
    sourceView (history.1 n) = (datum compact).orbit n s ∧
      (history.1 n).content (.inr 0) = naturalSection compact (encodeNFormula φ) ∧
      (history.1 n).content (.inr 1) = naturalSection compact q ∧
      ∀ j, (history.1 n).content (.inr (j + 2)) = naturalSection compact (ρ j) := by
  rw [packet_history_identification h history hh]
  have hp := proofMember_history h n
  exact ⟨hp.1, hp.2.2.2⟩

end Concise.MemberGeometry
