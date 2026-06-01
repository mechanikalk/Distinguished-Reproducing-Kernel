import Drk.Papers.DistinguishedReproducingKernel

/-!
# Logic from DRK

Scratch logicality and Gödel non-transfer lemmas.

There is only one DRK root in this development:
`DistinguishedReproducingKernel.DRKEquation`.  This file does not introduce a
second logical closure datum or a parallel `T_B^log` structure.  Instead it
formalizes the authority conditions that sit above the existing DRK root:
admission, reproduction, failure modes, and non-transfer of formal witnesses.
-/

namespace Drk
namespace Logic

universe u

/-- A claimed use of a logical system fails admissibility when it claims
authority for a state that is not admitted. -/
def AdmissibilityFailure {State : Type u}
    (Admitted ClaimedAuthority : State -> Prop) : Prop :=
  exists state, ClaimedAuthority state ∧ Not (Admitted state)

/-- A rule fails reproduction when it carries an admitted state to a produced
state that is not admitted. -/
def ReproductionFailure {State : Type u}
    (Admitted : State -> Prop)
    (produces : State -> State -> Prop) : Prop :=
  exists input, exists output,
    Admitted input ∧ produces input output ∧ Not (Admitted output)

/-- Logicality incompleteness is either failed admission or failed
reproduction. -/
def LogicalityIncomplete {State : Type u}
    (Admitted ClaimedAuthority : State -> Prop)
    (produces : State -> State -> Prop) : Prop :=
  AdmissibilityFailure Admitted ClaimedAuthority ∨
    ReproductionFailure Admitted produces

/-- A system functions as logic for a target only when claimed authority implies
admission and production preserves admission. -/
structure FunctionsAsLogicFor (State : Type u) where
  Admitted : State -> Prop
  ClaimedAuthority : State -> Prop
  produces : State -> State -> Prop
  authority_admitted : forall state, ClaimedAuthority state -> Admitted state
  reproductive :
    forall input output,
      Admitted input -> produces input output -> Admitted output

namespace FunctionsAsLogicFor

/-- Projection of the whole-state admissibility requirement. -/
theorem requires_admissibility
    (F : FunctionsAsLogicFor State) :
    forall state, F.ClaimedAuthority state -> F.Admitted state := by
  exact F.authority_admitted

/-- Projection of the reproduction/completeness requirement. -/
theorem requires_reproduction
    (F : FunctionsAsLogicFor State) :
    forall input output,
      F.Admitted input -> F.produces input output -> F.Admitted output := by
  exact F.reproductive

/-- A functioning logic has no admissibility failure. -/
theorem no_admissibility_failure
    (F : FunctionsAsLogicFor State) :
    Not (AdmissibilityFailure F.Admitted F.ClaimedAuthority) := by
  intro hFailure
  rcases hFailure with ⟨state, hAuthority, hNotAdmitted⟩
  exact hNotAdmitted (F.authority_admitted state hAuthority)

/-- A functioning logic has no reproduction failure. -/
theorem no_reproduction_failure
    (F : FunctionsAsLogicFor State) :
    Not (ReproductionFailure F.Admitted F.produces) := by
  intro hFailure
  rcases hFailure with ⟨input, output, hAdmitted, hProduces, hNotAdmitted⟩
  exact hNotAdmitted (F.reproductive input output hAdmitted hProduces)

/-- A functioning logic is not logically incomplete in this closure-authority
sense. -/
theorem not_logicalityIncomplete
    (F : FunctionsAsLogicFor State) :
    Not (LogicalityIncomplete F.Admitted F.ClaimedAuthority F.produces) := by
  intro hIncomplete
  cases hIncomplete with
  | inl hAdmission => exact no_admissibility_failure F hAdmission
  | inr hReproduction => exact no_reproduction_failure F hReproduction

end FunctionsAsLogicFor

/-- Admissibility lemma: if authority requires admission, a non-admitted state
has no logical authority. -/
theorem admissibility_lemma
    {State : Type u}
    (Admitted ClaimedAuthority : State -> Prop)
    (state : State)
    (hAuthorityRequiresAdmission :
      forall state, ClaimedAuthority state -> Admitted state)
    (hNotAdmitted : Not (Admitted state)) :
    Not (ClaimedAuthority state) := by
  intro hAuthority
  exact hNotAdmitted (hAuthorityRequiresAdmission state hAuthority)

/-- A single inadmissible authority claim is logicality incompleteness. -/
theorem logicality_incompleteness_of_not_admitted
    {State : Type u}
    (Admitted ClaimedAuthority : State -> Prop)
    (produces : State -> State -> Prop)
    (state : State)
    (hAuthority : ClaimedAuthority state)
    (hNotAdmitted : Not (Admitted state)) :
    LogicalityIncomplete Admitted ClaimedAuthority produces := by
  exact Or.inl ⟨state, hAuthority, hNotAdmitted⟩

/-- A single admitted input whose produced state is not admitted is logicality
incompleteness. -/
theorem logicality_incompleteness_of_not_reproductive
    {State : Type u}
    (Admitted ClaimedAuthority : State -> Prop)
    (produces : State -> State -> Prop)
    (input output : State)
    (hAdmitted : Admitted input)
    (hProduces : produces input output)
    (hOutputNotAdmitted : Not (Admitted output)) :
    LogicalityIncomplete Admitted ClaimedAuthority produces := by
  exact Or.inr ⟨input, output, hAdmitted, hProduces, hOutputNotAdmitted⟩

/-- A generic independence witness: admissibility can hold while reproduction
fails. -/
theorem admissibility_without_reproduction_witness
    (Admissibility Reproduction : Prop)
    (hAdmissibility : Admissibility)
    (hNotReproduction : Not Reproduction) :
    Admissibility ∧ Not Reproduction := by
  exact ⟨hAdmissibility, hNotReproduction⟩

/-- A generic independence witness: reproduction can hold while an authority
claim fails admission. -/
theorem reproduction_without_admissibility_witness
    (Admissibility Reproduction : Prop)
    (hReproduction : Reproduction)
    (hNotAdmissibility : Not Admissibility) :
    Reproduction ∧ Not Admissibility := by
  exact ⟨hReproduction, hNotAdmissibility⟩

/-- A Gödel witness-state is a whole target-domain state plus the status the
transfer argument asks the target to recognize. -/
structure GodelWitnessState (State : Type u) where
  witnessState : State
  assertedStatus : Prop

/-- Gödel non-transfer: target authority requires both whole-state admission
and reproduction of the asserted status.  Failure of either condition blocks
transfer. -/
theorem godel_nonTransfer
    {State : Type u}
    (Admitted : State -> Prop)
    (StatusReproduced : State -> Prop -> Prop)
    (W : GodelWitnessState State)
    (TargetAuthority : Prop)
    (hAuthorityRequires :
      TargetAuthority ->
        Admitted W.witnessState ∧
          StatusReproduced W.witnessState W.assertedStatus)
    (hFailure :
      Not (Admitted W.witnessState) ∨
        Not (StatusReproduced W.witnessState W.assertedStatus)) :
    Not TargetAuthority := by
  intro hAuthority
  have hConditions := hAuthorityRequires hAuthority
  cases hFailure with
  | inl hNotAdmitted => exact hNotAdmitted hConditions.1
  | inr hNotReproduced => exact hNotReproduced hConditions.2

/-- Formal syntax alone does not provide authority for a target state unless a
bridge proves admission of that interpreted state. -/
theorem formalSyntax_not_authority_without_admission
    {Formal State : Type u}
    (WellFormed : Formal -> Prop)
    (interpState : Formal -> State)
    (Admitted ClaimedAuthority : State -> Prop)
    (formula : Formal)
    (hAuthorityRequiresAdmission :
      forall state, ClaimedAuthority state -> Admitted state)
    (_hWellFormed : WellFormed formula)
    (hNotAdmitted : Not (Admitted (interpState formula))) :
    Not (ClaimedAuthority (interpState formula)) := by
  exact admissibility_lemma
    Admitted ClaimedAuthority (interpState formula)
    hAuthorityRequiresAdmission hNotAdmitted

/-- Under an interpretation into a target domain, formal consequence has target
authority only if interpreted consequences preserve target admissibility. -/
theorem interpreted_consequence_preserves_admissibility
    {Formal Physical : Type u}
    (Interp : Formal -> Physical)
    (AdmittedPhysical : Physical -> Prop)
    (Consequence : Formal -> Formal -> Prop)
    (FormalAuthorityForTarget : Prop)
    (hAuthorityRequires :
      FormalAuthorityForTarget ->
        forall a b,
          Consequence a b ->
            AdmittedPhysical (Interp a) ->
              AdmittedPhysical (Interp b))
    (hAuthority : FormalAuthorityForTarget) :
    forall a b,
      Consequence a b ->
        AdmittedPhysical (Interp a) ->
          AdmittedPhysical (Interp b) := by
  exact hAuthorityRequires hAuthority

/-- A closed object-level logical package.

The connectives and rules here are not Lean's connectives.  They are
branch-local operations on object-language formulas, together with the laws
that certify those operations as closed logical constructors/rules.
-/
structure ClosedLogicalOperations (Object Formula : Type u) where
  ClosedFormula : Formula -> Prop
  implies : Formula -> Formula -> Formula
  conjoin : Formula -> Formula -> Formula
  negate : Formula -> Formula
  disjoin : Formula -> Formula -> Formula
  iffFormula : Formula -> Formula -> Formula
  forAllFormula : (Object -> Formula) -> Formula
  existsFormula : (Object -> Formula) -> Formula
  ClosedImplication : Formula -> Formula -> Formula -> Prop
  ClosedConjunction : Formula -> Formula -> Formula -> Prop
  ClosedNegation : Formula -> Formula -> Prop
  ClosedDisjunction : Formula -> Formula -> Formula -> Prop
  ClosedEquivalence : Formula -> Formula -> Formula -> Prop
  ClosedUniversal : (Object -> Formula) -> Formula -> Prop
  ClosedExistential : (Object -> Formula) -> Formula -> Prop
  implication_closed :
    forall antecedent consequent,
      ClosedImplication antecedent consequent
        (implies antecedent consequent)
  conjunction_closed :
    forall left right, ClosedConjunction left right (conjoin left right)
  negation_closed : forall formula, ClosedNegation formula (negate formula)
  disjunction_closed :
    forall left right, ClosedDisjunction left right (disjoin left right)
  equivalence_closed :
    forall left right, ClosedEquivalence left right (iffFormula left right)
  universal_closed :
    forall body, ClosedUniversal body (forAllFormula body)
  existential_closed :
    forall body, ClosedExistential body (existsFormula body)
  modusPonens_closed :
    forall antecedent consequent,
      ClosedFormula (implies antecedent consequent) ->
      ClosedFormula antecedent ->
      ClosedFormula consequent
  conjunction_left_closed :
    forall left right,
      ClosedFormula (conjoin left right) -> ClosedFormula left
  conjunction_right_closed :
    forall left right,
      ClosedFormula (conjoin left right) -> ClosedFormula right

/-- Extract any object-level logical package carried by a DRK output witness.

This is the key move: the later connective theorems consume the package
extracted from the single DRK root instead of assuming each rule separately.
-/
def closedLogic_from_drk_output
    (E : DistinguishedReproducingKernel.DRKEquation)
    (ClosedLogic : Type u)
    (witness : E.Domain)
    (hBasis : E.basis witness)
    (hReadOutput : E.output witness -> ClosedLogic) :
    ClosedLogic := by
  exact hReadOutput
    (DistinguishedReproducingKernel.DRKEquation.substate_output
      E witness hBasis)

/-- Extract the full closed object-level logical package from DRK output. -/
def closedLogicalOperations_from_drk_output
    (E : DistinguishedReproducingKernel.DRKEquation)
    {Object Formula : Type u}
    (witness : E.Domain)
    (hBasis : E.basis witness)
    (hReadOutput :
      E.output witness -> ClosedLogicalOperations Object Formula) :
    ClosedLogicalOperations Object Formula := by
  exact closedLogic_from_drk_output
    E (ClosedLogicalOperations Object Formula) witness hBasis hReadOutput

namespace ClosedLogicalOperations

/-- Object-level implication extracted from the DRK-produced logical package. -/
theorem implication_from_drk_logic
    (E : DistinguishedReproducingKernel.DRKEquation)
    {Object Formula : Type u}
    (witness : E.Domain)
    (hBasis : E.basis witness)
    (hReadOutput :
      E.output witness -> ClosedLogicalOperations Object Formula) :
    forall antecedent consequent,
      (closedLogicalOperations_from_drk_output
        E witness hBasis hReadOutput).ClosedImplication
        antecedent consequent
        ((closedLogicalOperations_from_drk_output
          E witness hBasis hReadOutput).implies antecedent consequent) := by
  exact (closedLogicalOperations_from_drk_output
    E witness hBasis hReadOutput).implication_closed

/-- Object-level conjunction extracted from the DRK-produced logical package. -/
theorem conjunction_from_drk_logic
    (E : DistinguishedReproducingKernel.DRKEquation)
    {Object Formula : Type u}
    (witness : E.Domain)
    (hBasis : E.basis witness)
    (hReadOutput :
      E.output witness -> ClosedLogicalOperations Object Formula) :
    forall left right,
      (closedLogicalOperations_from_drk_output
        E witness hBasis hReadOutput).ClosedConjunction
        left right
        ((closedLogicalOperations_from_drk_output
          E witness hBasis hReadOutput).conjoin left right) := by
  exact (closedLogicalOperations_from_drk_output
    E witness hBasis hReadOutput).conjunction_closed

/-- Object-level negation extracted from the DRK-produced logical package. -/
theorem negation_from_drk_logic
    (E : DistinguishedReproducingKernel.DRKEquation)
    {Object Formula : Type u}
    (witness : E.Domain)
    (hBasis : E.basis witness)
    (hReadOutput :
      E.output witness -> ClosedLogicalOperations Object Formula) :
    forall formula,
      (closedLogicalOperations_from_drk_output
        E witness hBasis hReadOutput).ClosedNegation formula
        ((closedLogicalOperations_from_drk_output
          E witness hBasis hReadOutput).negate formula) := by
  exact (closedLogicalOperations_from_drk_output
    E witness hBasis hReadOutput).negation_closed

/-- Object-level disjunction extracted from the DRK-produced logical package. -/
theorem disjunction_from_drk_logic
    (E : DistinguishedReproducingKernel.DRKEquation)
    {Object Formula : Type u}
    (witness : E.Domain)
    (hBasis : E.basis witness)
    (hReadOutput :
      E.output witness -> ClosedLogicalOperations Object Formula) :
    forall left right,
      (closedLogicalOperations_from_drk_output
        E witness hBasis hReadOutput).ClosedDisjunction
        left right
        ((closedLogicalOperations_from_drk_output
          E witness hBasis hReadOutput).disjoin left right) := by
  exact (closedLogicalOperations_from_drk_output
    E witness hBasis hReadOutput).disjunction_closed

/-- Object-level equivalence extracted from the DRK-produced logical package. -/
theorem equivalence_from_drk_logic
    (E : DistinguishedReproducingKernel.DRKEquation)
    {Object Formula : Type u}
    (witness : E.Domain)
    (hBasis : E.basis witness)
    (hReadOutput :
      E.output witness -> ClosedLogicalOperations Object Formula) :
    forall left right,
      (closedLogicalOperations_from_drk_output
        E witness hBasis hReadOutput).ClosedEquivalence
        left right
        ((closedLogicalOperations_from_drk_output
          E witness hBasis hReadOutput).iffFormula left right) := by
  exact (closedLogicalOperations_from_drk_output
    E witness hBasis hReadOutput).equivalence_closed

/-- Object-level universal quantification extracted from the DRK package. -/
theorem universal_from_drk_logic
    (E : DistinguishedReproducingKernel.DRKEquation)
    {Object Formula : Type u}
    (witness : E.Domain)
    (hBasis : E.basis witness)
    (hReadOutput :
      E.output witness -> ClosedLogicalOperations Object Formula) :
    forall body,
      (closedLogicalOperations_from_drk_output
        E witness hBasis hReadOutput).ClosedUniversal body
        ((closedLogicalOperations_from_drk_output
          E witness hBasis hReadOutput).forAllFormula body) := by
  exact (closedLogicalOperations_from_drk_output
    E witness hBasis hReadOutput).universal_closed

/-- Object-level existential quantification extracted from the DRK package. -/
theorem existential_from_drk_logic
    (E : DistinguishedReproducingKernel.DRKEquation)
    {Object Formula : Type u}
    (witness : E.Domain)
    (hBasis : E.basis witness)
    (hReadOutput :
      E.output witness -> ClosedLogicalOperations Object Formula) :
    forall body,
      (closedLogicalOperations_from_drk_output
        E witness hBasis hReadOutput).ClosedExistential body
        ((closedLogicalOperations_from_drk_output
          E witness hBasis hReadOutput).existsFormula body) := by
  exact (closedLogicalOperations_from_drk_output
    E witness hBasis hReadOutput).existential_closed

/-- Closed modus ponens extracted from the DRK-produced logical package. -/
theorem modusPonens_from_drk_logic
    (E : DistinguishedReproducingKernel.DRKEquation)
    {Object Formula : Type u}
    (witness : E.Domain)
    (hBasis : E.basis witness)
    (hReadOutput :
      E.output witness -> ClosedLogicalOperations Object Formula)
    (antecedent consequent : Formula)
    (hClosedImplication :
      (closedLogicalOperations_from_drk_output
        E witness hBasis hReadOutput).ClosedFormula
        ((closedLogicalOperations_from_drk_output
          E witness hBasis hReadOutput).implies antecedent consequent))
    (hClosedAntecedent :
      (closedLogicalOperations_from_drk_output
        E witness hBasis hReadOutput).ClosedFormula antecedent) :
    (closedLogicalOperations_from_drk_output
      E witness hBasis hReadOutput).ClosedFormula consequent := by
  exact (closedLogicalOperations_from_drk_output
    E witness hBasis hReadOutput).modusPonens_closed
      antecedent consequent hClosedImplication hClosedAntecedent

/-- Closed conjunction-left elimination extracted from the DRK package. -/
theorem conjunction_left_from_drk_logic
    (E : DistinguishedReproducingKernel.DRKEquation)
    {Object Formula : Type u}
    (witness : E.Domain)
    (hBasis : E.basis witness)
    (hReadOutput :
      E.output witness -> ClosedLogicalOperations Object Formula)
    (left right : Formula)
    (hClosedConjunction :
      (closedLogicalOperations_from_drk_output
        E witness hBasis hReadOutput).ClosedFormula
        ((closedLogicalOperations_from_drk_output
          E witness hBasis hReadOutput).conjoin left right)) :
    (closedLogicalOperations_from_drk_output
      E witness hBasis hReadOutput).ClosedFormula left := by
  exact (closedLogicalOperations_from_drk_output
    E witness hBasis hReadOutput).conjunction_left_closed
      left right hClosedConjunction

/-- Closed conjunction-right elimination extracted from the DRK package. -/
theorem conjunction_right_from_drk_logic
    (E : DistinguishedReproducingKernel.DRKEquation)
    {Object Formula : Type u}
    (witness : E.Domain)
    (hBasis : E.basis witness)
    (hReadOutput :
      E.output witness -> ClosedLogicalOperations Object Formula)
    (left right : Formula)
    (hClosedConjunction :
      (closedLogicalOperations_from_drk_output
        E witness hBasis hReadOutput).ClosedFormula
        ((closedLogicalOperations_from_drk_output
          E witness hBasis hReadOutput).conjoin left right)) :
    (closedLogicalOperations_from_drk_output
      E witness hBasis hReadOutput).ClosedFormula right := by
  exact (closedLogicalOperations_from_drk_output
    E witness hBasis hReadOutput).conjunction_right_closed
      left right hClosedConjunction

end ClosedLogicalOperations

/-- The single DRK root can be consumed as an admitted production event by any
logic layer whose state type is the DRK predicate-state type.

This is a bridge theorem, not a new closure datum: all closure content comes
from `DRKEquation`.
-/
theorem drk_root_production_is_reproductive_when_output_admitted
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Admitted :
      (E.Domain -> Prop) -> Prop)
    (produces :
      (E.Domain -> Prop) -> (E.Domain -> Prop) -> Prop)
    (hInputAdmitted : Admitted E.input)
    (hOutputAdmitted : Admitted E.output)
    (hDRKProduces :
      E.closure E.input = (E.basis, E.output) ->
        produces E.input E.output) :
    Admitted E.input ∧ produces E.input E.output ∧ Admitted E.output := by
  exact ⟨hInputAdmitted,
    hDRKProduces
      (DistinguishedReproducingKernel.DRKEquation.closure_value_constraint E),
    hOutputAdmitted⟩

end Logic
end Drk
