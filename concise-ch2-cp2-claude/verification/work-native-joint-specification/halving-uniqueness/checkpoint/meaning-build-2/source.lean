import NativeJointHalvingUniquenessCore
import NativeJointIncidenceHalvingMeaning

/-! Uniqueness of the already constructed incidence-halving operation.
No new existence hypothesis is supplied: the literal state-frame join/meet
halving's previously proved additivity and doubling laws instantiate the
Init-only implication. Its commutation with the companion follows abstractly
from additivity, without reusing the coordinate commutation proof.
This is uniqueness of an operation on the fixed actual point space, not
uniqueness or foundational closure of the entire CH²/CP² datum. The admitted
state, calibration and complex-model comparison are still prerequisites. -/
noncomputable section
namespace Concise.NativeJointIncidenceHalvingUniqueness
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open NativeJointActualOperatorNonfield NativeJointIncidenceHalvingMeaning

variable {compact : Bool} {Index : Type*}
variable (s : State compact Index) (hs : GluedAdmitted compact Index s)
include s hs

theorem incidence_halve_double (x : ActualPoint) :
    halving s hs (actualGroup.add x x) = x :=
  NativeJointHalvingUniquenessCore.halve_double actualGroup (halving s hs)
    (halving_additive s hs) (halving_doubles_to_identity s hs) x

theorem incidence_doubling_injective {x y : ActualPoint}
    (h : actualGroup.add x x = actualGroup.add y y) : x = y :=
  NativeJointHalvingUniquenessCore.doubling_injective actualGroup (halving s hs)
    (halving_additive s hs) (halving_doubles_to_identity s hs) h

theorem incidence_halving_unique (F : ActualPoint → ActualPoint)
    (hf : ∀ x, actualGroup.add (F x) (F x) = x) (x : ActualPoint) : F x = halving s hs x :=
  NativeJointHalvingUniquenessCore.halving_unique actualGroup (halving s hs)
    (halving_additive s hs) (halving_doubles_to_identity s hs) F hf x

theorem incidence_halving_commutes_additive (F : ActualPoint → ActualPoint)
    (hf : actualGroup.Additive F) (x : ActualPoint) :
    halving s hs (F x) = F (halving s hs x) :=
  NativeJointHalvingUniquenessCore.commutes_additive actualGroup (halving s hs)
    (halving_additive s hs) (halving_doubles_to_identity s hs) F hf x

/-- Companion commutation is now a consequence of operation uniqueness. -/
theorem incidence_halving_commutes_companion (x : ActualPoint) :
    halving s hs (actualTurn.act x) = actualTurn.act (halving s hs x) :=
  NativeJointHalvingUniquenessCore.commutes_quarterTurn actualGroup (halving s hs)
    (halving_additive s hs) (halving_doubles_to_identity s hs) actualTurn x

theorem any_actual_halving_additive (F : ActualPoint → ActualPoint)
    (hf : ∀ x, actualGroup.add (F x) (F x) = x) : actualGroup.Additive F :=
  NativeJointHalvingUniquenessCore.any_halving_additive actualGroup (halving s hs)
    (halving_additive s hs) (halving_doubles_to_identity s hs) F hf

/-- Two admitted calibrations construct the same readout point operation.
The states themselves are not asserted equal. -/
theorem incidence_halving_agrees_across_frames {compact' : Bool} {Index' : Type*}
    (t : State compact' Index') (ht : GluedAdmitted compact' Index' t) (x : ActualPoint) :
    halving t ht x = halving s hs x :=
  incidence_halving_unique s hs (halving t ht) (halving_doubles_to_identity t ht) x

end Concise.NativeJointIncidenceHalvingUniqueness
