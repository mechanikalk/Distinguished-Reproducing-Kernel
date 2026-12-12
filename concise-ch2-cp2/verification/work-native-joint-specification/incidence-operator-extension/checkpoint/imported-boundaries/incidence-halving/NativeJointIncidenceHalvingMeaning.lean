import NativeJointIncidenceHalving
import NativeJointActualOperatorNonfield

/-! The incidence-derived halving map acts on the exact complex phase-one
companion point space. Its additivity, doubling and commutation are derived
from the actual carried join/meet operation's proved readout. It supplies an
operator missing from the earlier integer-generated operator ring. Existing
admission, calibration, complex arithmetic and comparison assumptions remain;
no conclusion here constructs an entire field or removes those assumptions. -/
noncomputable section
namespace Concise.NativeJointIncidenceHalvingMeaning
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open NativeJointActualOperatorNonfield

variable {compact : Bool} {Index : Type*}
variable (s : State compact Index) (hs : GluedAdmitted compact Index s)

/-- Coordinate inputs are presented on the actual state's projective line;
the operation applied there is the literal carried incidence construction. -/
def halveScalar (x : ActualScalar) : ActualScalar :=
  ⟨CarriedInterpretation.readout s hs
    (NativeJointIncidenceHalving.halve s hs (CarriedInterpretation.ofComplex s hs x.down))⟩

def halving (x : ActualPoint) : ActualPoint := (halveScalar s hs x.1, halveScalar s hs x.2)

theorem halveScalar_readout (x : ActualScalar) : (halveScalar s hs x).down = x.down / 2 := by
  simp only [halveScalar, NativeJointIncidenceHalving.readout_halve, CarriedInterpretation.readout_ofComplex]

theorem halving_eq_ambient (x : ActualPoint) : halving s hs x = half x := by
  apply Prod.ext <;> apply ULift.ext
  · exact halveScalar_readout s hs x.1
  · exact halveScalar_readout s hs x.2

theorem halving_additive : actualGroup.Additive (halving s hs) := by
  intro x y
  rw [halving_eq_ambient, halving_eq_ambient, halving_eq_ambient]
  apply Prod.ext <;> apply ULift.ext
  · exact add_div x.1.down y.1.down 2
  · exact add_div x.2.down y.2.down 2

theorem halving_doubles_to_identity (x : ActualPoint) :
    actualGroup.add (halving s hs x) (halving s hs x) = x := by
  rw [halving_eq_ambient]
  exact full_point_space_allows_halving x

theorem halving_commutes_actual_turn (x : ActualPoint) :
    halving s hs (actualTurn.act x) = actualTurn.act (halving s hs x) := by
  rw [halving_eq_ambient, halving_eq_ambient]
  apply Prod.ext <;> apply ULift.ext
  · change -(1 * star x.2.down) / 2 = -(1 * star (x.2.down / 2))
    simp only [one_mul, star_div₀, star_ofNat, neg_div]
  · change (1 * star x.1.down) / 2 = 1 * star (x.1.down / 2)
    simp only [one_mul, star_div₀, star_ofNat]

/-- This is the exact existing companion, not an unrelated square root. -/
theorem halving_commutes_exact_companion (x : ActualPoint) :
    halving s hs (NativeJointQuarterTurnMeaning.QuarterTurn NativeJointSentenceMeaning.complexOps
      NativeJointSentenceMeaning.complexOps.one x) =
    NativeJointQuarterTurnMeaning.QuarterTurn NativeJointSentenceMeaning.complexOps
      NativeJointSentenceMeaning.complexOps.one (halving s hs x) :=
  halving_commutes_actual_turn s hs x

/-- No scalar of the old ring acts as this incidence-derived map. -/
theorem incidence_halving_not_generated :
    ¬ ∃ a : ActualOperatorScalar,
      ∀ x, NativeJointOperatorScalarsQuotient.act actualGroup actualTurn a x = halving s hs x := by
  rintro ⟨a, ha⟩
  exact halving_not_generated ⟨a, fun x => (ha x).trans (halving_eq_ambient s hs x)⟩

theorem incidence_supplies_missing_operator :
    actualGroup.Additive (halving s hs) ∧
    (∀ x, actualGroup.add (halving s hs x) (halving s hs x) = x) ∧
    (∀ x, halving s hs (actualTurn.act x) = actualTurn.act (halving s hs x)) ∧
    ¬ ∃ a : ActualOperatorScalar,
      ∀ x, NativeJointOperatorScalarsQuotient.act actualGroup actualTurn a x = halving s hs x :=
  ⟨halving_additive s hs, halving_doubles_to_identity s hs,
    halving_commutes_actual_turn s hs, incidence_halving_not_generated s hs⟩

end Concise.NativeJointIncidenceHalvingMeaning
