import Concise.CarriedInterpretation

/-! Halving on the admitted state's actual carried projective number line.
The denominator is constructed by incidence addition of the constructed unit
with itself. Division evaluates the existing join/meet AST. No scalar inverse
or division occurs in the operation data; these appear only in readout proofs.
The existing admitted state, calibrated complex frame and quotient foundations
remain prerequisites. This does not construct an admitted state from scratch. -/
noncomputable section
namespace Concise.NativeJointIncidenceHalving
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open ProjectiveArithmetic.Construction

variable {compact : Bool} {Index : Type*}
variable (s : State compact Index) (hs : GluedAdmitted compact Index s)

def twoRepresentative : CarriedInterpretation.Representative s hs :=
  CarriedInterpretation.representativeAdd s hs
    (CarriedInterpretation.unitRepresentative s hs)
    (CarriedInterpretation.unitRepresentative s hs)

def two : CarriedInterpretation.Point s hs :=
  CarriedInterpretation.add s hs (CarriedInterpretation.one s hs) (CarriedInterpretation.one s hs)

theorem two_classOf : two s hs = CarriedInterpretation.classOf s hs (twoRepresentative s hs) := rfl

theorem readout_two : CarriedInterpretation.readout s hs (two s hs) = 2 := by
  simp only [two, CarriedInterpretation.readout_add, CarriedInterpretation.readout_one]
  norm_num

theorem two_ne_zero : two s hs ≠ CarriedInterpretation.zero s hs := by
  apply (CarriedInterpretation.ne_zero_iff_readout s hs _).mpr
  rw [readout_two]
  exact _root_.two_ne_zero

theorem twoRepresentative_nonzero :
    ProjectiveArithmetic.readout (CarriedInterpretation.toNumber s hs (twoRepresentative s hs)) ≠ 0 := by
  change CarriedInterpretation.readout s hs (CarriedInterpretation.classOf s hs (twoRepresentative s hs)) ≠ 0
  rw [← two_classOf, readout_two]
  exact _root_.two_ne_zero

def halve (p : CarriedInterpretation.Point s hs) : CarriedInterpretation.Point s hs :=
  CarriedInterpretation.division s hs p (two s hs) (two_ne_zero s hs)

def halveRepresentative (p : CarriedInterpretation.Representative s hs) :
    CarriedInterpretation.Representative s hs :=
  CarriedInterpretation.representativeDivision s hs p (twoRepresentative s hs)
    (twoRepresentative_nonzero s hs)

/-- Exact data identity: the representative is the existing join/meet tree. -/
theorem halveRepresentative_literal (p : CarriedInterpretation.Representative s hs) :
    (halveRepresentative s hs p).val =
      eval (CarriedArithmetic.stateFrame s hs p.val (twoRepresentative s hs).val)
        ProjectiveReciprocal.divisionConstruction := rfl

/-- Every leaf and intermediate join/meet is nonzero on this domain. -/
theorem halveRepresentative_valid (p : CarriedInterpretation.Representative s hs) :
    Valid (CarriedArithmetic.stateFrame s hs p.val (twoRepresentative s hs).val)
      ProjectiveReciprocal.divisionConstruction :=
  CarriedInterpretation.representativeDivision_valid s hs p (twoRepresentative s hs)
    (twoRepresentative_nonzero s hs)

theorem halve_classOf (p : CarriedInterpretation.Representative s hs) :
    halve s hs (CarriedInterpretation.classOf s hs p) =
      CarriedInterpretation.classOf s hs (halveRepresentative s hs p) := rfl

theorem readout_halve (p : CarriedInterpretation.Point s hs) :
    CarriedInterpretation.readout s hs (halve s hs p) = CarriedInterpretation.readout s hs p / 2 := by
  simp only [halve, CarriedInterpretation.readout_division, readout_two]

theorem halve_add (p q : CarriedInterpretation.Point s hs) :
    halve s hs (CarriedInterpretation.add s hs p q) =
      CarriedInterpretation.add s hs (halve s hs p) (halve s hs q) := by
  apply CarriedInterpretation.readout_injective s hs
  simp only [readout_halve, CarriedInterpretation.readout_add]
  exact add_div _ _ _

theorem halve_double (p : CarriedInterpretation.Point s hs) :
    CarriedInterpretation.add s hs (halve s hs p) (halve s hs p) = p := by
  apply CarriedInterpretation.readout_injective s hs
  simp only [CarriedInterpretation.readout_add, readout_halve]
  exact add_halves _

/-- The new scalar is a genuine inverse of the constructed two. -/
theorem two_mul_half_one :
    CarriedInterpretation.mul s hs (two s hs) (halve s hs (CarriedInterpretation.one s hs)) =
      CarriedInterpretation.one s hs := by
  apply CarriedInterpretation.readout_injective s hs
  simp only [CarriedInterpretation.readout_mul, readout_two, readout_halve,
    CarriedInterpretation.readout_one]
  norm_num

end Concise.NativeJointIncidenceHalving
