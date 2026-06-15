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

/-- A Gödel witness-state is a whole target-domain state plus an object-level
status the transfer argument asks the target to recognize. -/
structure GodelWitnessState (State Status : Type u) where
  witnessState : State
  assertedStatus : Status

/-- Gödel non-transfer: target authority requires both whole-state admission
and reproduction of the asserted status.  Failure of either condition blocks
transfer. -/
theorem godel_nonTransfer
    {State : Type u}
    {Status : Type u}
    (Admitted : State -> Prop)
    (StatusReproduced : State -> Status -> Prop)
    (W : GodelWitnessState State Status)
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

/-- An object is represented inside a DRK state when some state witness carries
that object under the branch-local representation relation. -/
def DRKStateRepresents
    (state : Domain -> Prop)
    (Represents : Domain -> Object -> Prop)
    (object : Object) : Prop :=
  exists witness, state witness ∧ Represents witness object

/-- Object-by-object DRK input admissibility. -/
def DRKInputAdmissibleObject
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> Object -> Prop)
    (object : Object) : Prop :=
  DRKStateRepresents E.input Represents object

/-- Object-by-object DRK closure.  This is the object-level property that
replaces a separate logical arena. -/
def DRKClosedObject
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> Object -> Prop)
    (object : Object) : Prop :=
  DRKStateRepresents E.output Represents object

/-- Object-by-object DRK authority: an object has authority only by being
closed in the output of the single DRK root. -/
def DRKAuthoritativeObject
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> Object -> Prop)
    (object : Object) : Prop :=
  DRKClosedObject E Represents object

/-- A DRK-native set is a state predicate over the one DRK root's domain. -/
abbrev DRKNativeSet (E : DistinguishedReproducingKernel.DRKEquation) : Type u :=
  E.Domain -> Prop

/-- Native subset is the DRK substate relation, not imported set theory. -/
def DRKNativeSubset
    (E : DistinguishedReproducingKernel.DRKEquation)
    (A B : DRKNativeSet E) : Prop :=
  DistinguishedReproducingKernel.Substate A B

/-- Native proper subset is the DRK strict-substate relation. -/
def DRKNativeProperSubset
    (E : DistinguishedReproducingKernel.DRKEquation)
    (A B : DRKNativeSet E) : Prop :=
  DistinguishedReproducingKernel.StrictSubstate A B

/-- Elementwise input-admissibility for a native set: every member lies in the
DRK input state. -/
def DRKInputAdmissibleNativeSet
    (E : DistinguishedReproducingKernel.DRKEquation)
    (S : DRKNativeSet E) : Prop :=
  DRKNativeSubset E S E.input

/-- Elementwise closure for a native set: every member survives in the DRK
output state. -/
def DRKClosedNativeSet
    (E : DistinguishedReproducingKernel.DRKEquation)
    (S : DRKNativeSet E) : Prop :=
  DRKNativeSubset E S E.output

/-- Native-set authority requires elementwise DRK closure. -/
def DRKAuthoritativeNativeSet
    (E : DistinguishedReproducingKernel.DRKEquation)
    (S : DRKNativeSet E) : Prop :=
  DRKClosedNativeSet E S

/-- Native subset is reflexive. -/
theorem drk_native_subset_refl
    (E : DistinguishedReproducingKernel.DRKEquation)
    (S : DRKNativeSet E) :
    DRKNativeSubset E S S := by
  intro x hx
  exact hx

/-- Native subset is transitive. -/
theorem drk_native_subset_trans
    (E : DistinguishedReproducingKernel.DRKEquation)
    (A B C : DRKNativeSet E)
    (hAB : DRKNativeSubset E A B)
    (hBC : DRKNativeSubset E B C) :
    DRKNativeSubset E A C := by
  intro x hx
  exact hBC x (hAB x hx)

/-- The DRK basis native set is input-admissible. -/
theorem basis_native_set_input_admissible
    (E : DistinguishedReproducingKernel.DRKEquation) :
    DRKInputAdmissibleNativeSet E E.basis := by
  exact DistinguishedReproducingKernel.DRKEquation.substate_input E

/-- The DRK basis native set is closed in the output. -/
theorem basis_native_set_closed
    (E : DistinguishedReproducingKernel.DRKEquation) :
    DRKClosedNativeSet E E.basis := by
  exact DistinguishedReproducingKernel.DRKEquation.substate_output E

/-- The input native set is input-admissible by reflexivity. -/
theorem input_native_set_input_admissible
    (E : DistinguishedReproducingKernel.DRKEquation) :
    DRKInputAdmissibleNativeSet E E.input := by
  exact drk_native_subset_refl E E.input

/-- The output native set is closed by reflexivity. -/
theorem output_native_set_closed
    (E : DistinguishedReproducingKernel.DRKEquation) :
    DRKClosedNativeSet E E.output := by
  exact drk_native_subset_refl E E.output

/-- The DRK basis is properly contained in the input native set. -/
theorem basis_native_set_proper_input
    (E : DistinguishedReproducingKernel.DRKEquation) :
    DRKNativeProperSubset E E.basis E.input := by
  exact DistinguishedReproducingKernel.DRKEquation.strictSubstate_input E

/-- The DRK basis is properly contained in the output native set. -/
theorem basis_native_set_proper_output
    (E : DistinguishedReproducingKernel.DRKEquation) :
    DRKNativeProperSubset E E.basis E.output := by
  exact DistinguishedReproducingKernel.DRKEquation.strictSubstate_output E

/-- A basis member is an input-admissible member. -/
theorem basis_member_input_admissible
    (E : DistinguishedReproducingKernel.DRKEquation)
    (x : E.Domain)
    (hx : E.basis x) :
    E.input x := by
  exact DistinguishedReproducingKernel.DRKEquation.substate_input E x hx

/-- A basis member is a closed/output member. -/
theorem basis_member_closed
    (E : DistinguishedReproducingKernel.DRKEquation)
    (x : E.Domain)
    (hx : E.basis x) :
    E.output x := by
  exact DistinguishedReproducingKernel.DRKEquation.substate_output E x hx

/-- A closed native-set member is an output member. -/
theorem closed_native_set_member_output
    (E : DistinguishedReproducingKernel.DRKEquation)
    (S : DRKNativeSet E)
    (hClosed : DRKClosedNativeSet E S)
    (x : E.Domain)
    (hx : S x) :
    E.output x := by
  exact hClosed x hx

/-- An input-admissible native-set member is an input member. -/
theorem input_admissible_native_set_member_input
    (E : DistinguishedReproducingKernel.DRKEquation)
    (S : DRKNativeSet E)
    (hAdmitted : DRKInputAdmissibleNativeSet E S)
    (x : E.Domain)
    (hx : S x) :
    E.input x := by
  exact hAdmitted x hx

/-- If a native set has no elementwise DRK closure, it has no native-set
authority. -/
theorem no_native_set_authority_without_drk_closure
    (E : DistinguishedReproducingKernel.DRKEquation)
    (NativeSetAuthority : DRKNativeSet E -> Prop)
    (S : DRKNativeSet E)
    (hAuthorityRequiresDRK :
      forall S, NativeSetAuthority S -> DRKClosedNativeSet E S)
    (hNotClosed : Not (DRKClosedNativeSet E S)) :
    Not (NativeSetAuthority S) := by
  intro hAuthority
  exact hNotClosed (hAuthorityRequiresDRK S hAuthority)

/-- A native singleton is the state predicate containing exactly one DRK-domain
element. -/
def DRKNativeSingleton
    (E : DistinguishedReproducingKernel.DRKEquation)
    (x : E.Domain) : DRKNativeSet E :=
  fun y => y = x

/-- A singleton native set is input-admissible when its element is in the DRK
input state. -/
theorem native_singleton_input_admissible
    (E : DistinguishedReproducingKernel.DRKEquation)
    (x : E.Domain)
    (hx : E.input x) :
    DRKInputAdmissibleNativeSet E (DRKNativeSingleton E x) := by
  intro y hy
  rw [hy]
  exact hx

/-- A singleton native set is closed when its element is in the DRK output
state. -/
theorem native_singleton_closed
    (E : DistinguishedReproducingKernel.DRKEquation)
    (x : E.Domain)
    (hx : E.output x) :
    DRKClosedNativeSet E (DRKNativeSingleton E x) := by
  intro y hy
  rw [hy]
  exact hx

/-- A singleton native set is not closed when its element is not in the DRK
output state. -/
theorem native_singleton_not_closed_without_output
    (E : DistinguishedReproducingKernel.DRKEquation)
    (x : E.Domain)
    (hNotOutput : Not (E.output x)) :
    Not (DRKClosedNativeSet E (DRKNativeSingleton E x)) := by
  intro hClosed
  exact hNotOutput (hClosed x rfl)

/-- Any native set with a member outside the output state is not DRK-closed. -/
theorem native_set_not_closed_from_output_countermember
    (E : DistinguishedReproducingKernel.DRKEquation)
    (S : DRKNativeSet E)
    (x : E.Domain)
    (hx : S x)
    (hNotOutput : Not (E.output x)) :
    Not (DRKClosedNativeSet E S) := by
  intro hClosed
  exact hNotOutput (hClosed x hx)

/-- Input-admissibility of a native set does not rescue a member that fails
output closure. -/
theorem input_admissible_native_set_not_closed_from_output_countermember
    (E : DistinguishedReproducingKernel.DRKEquation)
    (S : DRKNativeSet E)
    (_hInputAdmissible : DRKInputAdmissibleNativeSet E S)
    (x : E.Domain)
    (hx : S x)
    (hNotOutput : Not (E.output x)) :
    Not (DRKClosedNativeSet E S) := by
  exact native_set_not_closed_from_output_countermember
    E S x hx hNotOutput

/-- A native subset of a closed native set is closed elementwise.  This is not a
composition principle for objects; it only says membership in the smaller
state still lands in the DRK output. -/
theorem native_subset_closed_of_closed_superset
    (E : DistinguishedReproducingKernel.DRKEquation)
    (S T : DRKNativeSet E)
    (hST : DRKNativeSubset E S T)
    (hTClosed : DRKClosedNativeSet E T) :
    DRKClosedNativeSet E S := by
  exact drk_native_subset_trans E S T E.output hST hTClosed

/-- A basis-carried object is DRK-closed because the single DRK root places the
basis inside the output state. -/
theorem drk_closed_object_from_basis_witness
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> Object -> Prop)
    (object : Object)
    (witness : E.Domain)
    (hBasis : E.basis witness)
    (hRepresents : Represents witness object) :
    DRKClosedObject E Represents object := by
  exact ⟨witness,
    DistinguishedReproducingKernel.DRKEquation.substate_output
      E witness hBasis,
    hRepresents⟩

/-- An output-carried object is DRK-closed. -/
theorem drk_closed_object_from_output_witness
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> Object -> Prop)
    (object : Object)
    (witness : E.Domain)
    (hOutput : E.output witness)
    (hRepresents : Represents witness object) :
    DRKClosedObject E Represents object := by
  exact ⟨witness, hOutput, hRepresents⟩

/-- Every authoritative object must carry the DRK-closed property. -/
theorem every_authoritative_object_is_drk_closed
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> Object -> Prop)
    (Authority : Object -> Prop)
    (hAuthorityRequiresDRK :
      forall object, Authority object -> DRKClosedObject E Represents object) :
    forall object, Authority object -> DRKClosedObject E Represents object := by
  exact hAuthorityRequiresDRK

/-- If an object has no DRK-closed witness, it has no authority. -/
theorem no_object_authority_without_drk_closure
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> Object -> Prop)
    (Authority : Object -> Prop)
    (object : Object)
    (hAuthorityRequiresDRK :
      forall object, Authority object -> DRKClosedObject E Represents object)
    (hNotClosed : Not (DRKClosedObject E Represents object)) :
    Not (Authority object) := by
  intro hAuthority
  exact hNotClosed (hAuthorityRequiresDRK object hAuthority)

/-- Candidate connectives are ordinary objects.  They have logical authority
only if they satisfy the same object-by-object DRK closure property. -/
theorem connective_authority_requires_drk_closure
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> Connective -> Prop)
    (ConnectiveAuthority : Connective -> Prop)
    (connective : Connective)
    (hAuthorityRequiresDRK :
      forall connective,
        ConnectiveAuthority connective ->
          DRKClosedObject E Represents connective)
    (hAuthority : ConnectiveAuthority connective) :
    DRKClosedObject E Represents connective := by
  exact hAuthorityRequiresDRK connective hAuthority

/-- Candidate inference rules are ordinary objects.  They have rule authority
only if they satisfy the same object-by-object DRK closure property. -/
theorem rule_authority_requires_drk_closure
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> Rule -> Prop)
    (RuleAuthority : Rule -> Prop)
    (rule : Rule)
    (hAuthorityRequiresDRK :
      forall rule, RuleAuthority rule -> DRKClosedObject E Represents rule)
    (hAuthority : RuleAuthority rule) :
    DRKClosedObject E Represents rule := by
  exact hAuthorityRequiresDRK rule hAuthority

/-- Pairwise DRK closure does not by itself authorize a composite object.

The theorem is deliberately negative in shape: even if both components are
DRK-closed, a composite remains unauthorized whenever it lacks its own
DRK-closed witness.
-/
theorem closed_objects_do_not_imply_closed_composite
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> Object -> Prop)
    (combine : Object -> Object -> Object)
    (left right : Object)
    (_hLeftClosed : DRKClosedObject E Represents left)
    (_hRightClosed : DRKClosedObject E Represents right)
    (hCompositeNotClosed :
      Not (DRKClosedObject E Represents (combine left right))) :
    Not (DRKClosedObject E Represents (combine left right)) := by
  exact hCompositeNotClosed

/-- A composite gains DRK closure only when the composite itself has an output
witness. -/
theorem composite_closed_from_own_output_witness
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> Object -> Prop)
    (combine : Object -> Object -> Object)
    (left right : Object)
    (witness : E.Domain)
    (hOutput : E.output witness)
    (hRepresentsComposite : Represents witness (combine left right)) :
    DRKClosedObject E Represents (combine left right) := by
  exact drk_closed_object_from_output_witness
    E Represents (combine left right) witness hOutput hRepresentsComposite

/-- A composite object has authority only by carrying its own DRK closure
property, not by inheriting authority from its components. -/
theorem composite_authority_requires_own_drk_closure
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> Object -> Prop)
    (combine : Object -> Object -> Object)
    (CompositeAuthority : Object -> Prop)
    (left right : Object)
    (hAuthorityRequiresDRK :
      forall object,
        CompositeAuthority object ->
          DRKClosedObject E Represents object)
    (hAuthority : CompositeAuthority (combine left right)) :
    DRKClosedObject E Represents (combine left right) := by
  exact hAuthorityRequiresDRK (combine left right) hAuthority

/-- A candidate Boolean value is just another object: it has Boolean authority
only if that value itself is DRK-closed. -/
theorem boolean_value_authority_requires_drk_closure
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> BooleanValue -> Prop)
    (BooleanValueAuthority : BooleanValue -> Prop)
    (value : BooleanValue)
    (hAuthorityRequiresDRK :
      forall value,
        BooleanValueAuthority value ->
          DRKClosedObject E Represents value)
    (hAuthority : BooleanValueAuthority value) :
    DRKClosedObject E Represents value := by
  exact hAuthorityRequiresDRK value hAuthority

/-- A candidate Boolean operation is also just another object: no truth table or
operation gains authority without its own DRK-closed object. -/
theorem boolean_operation_authority_requires_drk_closure
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> BooleanOperation -> Prop)
    (BooleanOperationAuthority : BooleanOperation -> Prop)
    (operation : BooleanOperation)
    (hAuthorityRequiresDRK :
      forall operation,
        BooleanOperationAuthority operation ->
          DRKClosedObject E Represents operation)
    (hAuthority : BooleanOperationAuthority operation) :
    DRKClosedObject E Represents operation := by
  exact hAuthorityRequiresDRK operation hAuthority

/-- A candidate set is an object too.  Set authority comes from DRK closure of
the set object itself, not from importing an external set theory. -/
theorem set_object_authority_requires_drk_closure
    (E : DistinguishedReproducingKernel.DRKEquation)
    (Represents : E.Domain -> SetObject -> Prop)
    (SetAuthority : SetObject -> Prop)
    (setObject : SetObject)
    (hAuthorityRequiresDRK :
      forall setObject,
        SetAuthority setObject ->
          DRKClosedObject E Represents setObject)
    (hAuthority : SetAuthority setObject) :
    DRKClosedObject E Represents setObject := by
  exact hAuthorityRequiresDRK setObject hAuthority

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
