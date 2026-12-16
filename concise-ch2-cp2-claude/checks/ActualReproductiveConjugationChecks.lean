import Drk.Papers.NoFreeParameters.ActualReproductiveConjugation
import Drk.Papers.NoFreeParameters.ActualStateTopology

open Drk.FPL ActualReproductiveConjugation GlobalReturnSuccessor IntrinsicPhaseSuccessor
open TrivialCharacterProjection (conjugatePoint)
open scoped ActualStateTopology

#print axioms canonical_kernel_fixed
#print axioms companion_conjugate
#print axioms sharedReturn_conjugate
#print axioms admitted_conjugate
#print axioms state_conjugation_involutive
#print axioms returned_kernel_conjugate
#print axioms successor_conjugate
#print axioms history_conjugate
#print axioms decoded_phase_conjugate
#print axioms presentation_values_conjugate
#print axioms action_conjugate
#print axioms realized_successor_conjugate

/-- Both curvature signs use the identical prescribed fiber conjugation. -/
example : kernelConjugation (KernelJetCarrier.kernel true 3) = KernelJetCarrier.kernel true 3 ∧
    kernelConjugation (KernelJetCarrier.kernel false 3) = KernelJetCarrier.kernel false 3 :=
  ⟨canonical_kernel_fixed true, canonical_kernel_fixed false⟩

/-- No state field is discarded by the representation change. -/
example (compact : Bool) (s : State compact (Fin 10)) :
    stateConjugation (stateConjugation s) = s := state_conjugation_involutive s

/-- The full existing pair output transports, including the computed kernel. -/
example (compact : Bool) (s : State compact (Fin 10)) :
    (gluedProposal compact (Fin 10)).action (stateConjugation s) =
      ((gluedProposal compact (Fin 10)).action s).map
        (fun y => (kernelConjugation y.1, stateConjugation y.2)) := action_conjugate s

/-- Proper carriage and the unit frame are preserved at admitted inputs. -/
example (compact : Bool) (s : State compact (Fin 10))
    (hs : GluedAdmitted compact (Fin 10) s) :
    GluedAdmitted compact (Fin 10) (stateConjugation s) := admitted_conjugate hs

/-- All recursive events are transported by the same rule. -/
example (compact : Bool) (s : State compact Unit) (n : ℕ) :
    ((gluedProposal compact Unit).successor^[n]) (stateConjugation s) =
      stateConjugation (((gluedProposal compact Unit).successor^[n]) s) := history_conjugate s n

/-- The phase from literal consecutive sections is conjugated, not dropped. -/
example (compact : Bool) (s : State compact Unit)
    (hs : GluedAdmitted compact Unit s) :
    ProducedPhaseFactorization.decode (ProducedPhaseFactorization.eventData (stateConjugation s)) =
      star (ProducedPhaseFactorization.decode (ProducedPhaseFactorization.eventData s)) :=
  decoded_phase_conjugate hs

/-- Positive realization check uses the actual family and its verified limits. -/
example (s : State true (Fin 10)) :
    (gluedProposal true (Fin 10)).successor (stateConjugation s) =
      stateConjugation ((gluedProposal true (Fin 10)).successor s) :=
  realized_successor_conjugate _ (GeneratedSectionPresentations.presentations_realize _ _) s

/-- Nonreal phase data is actually transported to its conjugate. -/
example (s : State true Unit) (hphase : s.phase = Complex.I) :
    (stateConjugation s).phase = -Complex.I := by
  simp [stateConjugation, hphase]
