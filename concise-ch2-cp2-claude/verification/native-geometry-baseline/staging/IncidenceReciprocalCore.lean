import Init
import Concise.IncidenceCertificateCore

/-!
Checked finite signed-polynomial coefficients for the actual reciprocal and
division incidence trees. These are homogeneous polynomial outputs, not field
inverse or division in the interpretation interface. A separate geometric
bridge identifies the literal syntax and handles validity, finite-output and
nonzero-denominator domains. This core uses only Init and existing constructive
coefficient machinery; Nat and Lean's kernel rules remain explicit foundations.
-/
namespace Concise.IncidenceReciprocalCoreDraft

open IncidenceCertificateCore

-- The order of every join/meet matches ProjectiveReciprocal literally.
def negativeDiagonal : Construction .point := .meet infinity (.join I U)
def verticalUnit : Construction .line := .join I Y

def reciprocalPivot (p : Construction .point) : Construction .point :=
  .meet (.join O (raise p)) verticalUnit

def reciprocalOrdinate (p : Construction .point) : Construction .point :=
  .meet (.join (reciprocalPivot p) X) yAxis

def reciprocalRecipe (p : Construction .point) : Construction .point :=
  .meet (.join (reciprocalOrdinate p) negativeDiagonal) xAxis

def reciprocalConstruction : Construction .point := reciprocalRecipe A

def divisionConstruction : Construction .point := mulRecipe A (reciprocalRecipe B)

def reciprocalOutput := eval symbolicFrame reciprocalConstruction
def divisionOutput := eval symbolicFrame divisionConstruction

def reciprocalTarget : Triple SignedPolynomial := (sX, sOne, sZero)
def divisionTarget : Triple SignedPolynomial := (sY, sX, sZero)

def reciprocalFormula := tripleFormula reciprocalOutput reciprocalTarget
def divisionFormula := tripleFormula divisionOutput divisionTarget

def reciprocalCertificate := tripleCertificate reciprocalOutput reciprocalTarget
def divisionCertificate := tripleCertificate divisionOutput divisionTarget

/-- Actual kernel computation checks every finite coefficient claim. -/
theorem reciprocal_accepted :
    CubicCheckerCore.check reciprocalCertificate reciprocalFormula = true := by decide

theorem division_accepted :
    CubicCheckerCore.check divisionCertificate divisionFormula = true := by decide

/-- The target's swapped homogeneous coordinates are substantive checked data. -/
theorem corrupted_division_rejected :
    CubicCheckerCore.check (tripleCertificate divisionOutput reciprocalTarget)
      (tripleFormula divisionOutput reciprocalTarget) = false := by decide

/-- No inverse, subtraction or cancellation is required in this interface. -/
theorem reciprocal_of_formula {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (x y : α) (h : CubicCheckerCore.Holds reciprocalFormula) :
    Balanced I x y reciprocalOutput.1 reciprocalTarget.1 ∧
      Balanced I x y reciprocalOutput.2.1 reciprocalTarget.2.1 ∧
      Balanced I x y reciprocalOutput.2.2 reciprocalTarget.2.2 :=
  triple_of_truth I x y reciprocalOutput reciprocalTarget h

theorem division_of_formula {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (x y : α) (h : CubicCheckerCore.Holds divisionFormula) :
    Balanced I x y divisionOutput.1 divisionTarget.1 ∧
      Balanced I x y divisionOutput.2.1 divisionTarget.2.1 ∧
      Balanced I x y divisionOutput.2.2 divisionTarget.2.2 :=
  triple_of_truth I x y divisionOutput divisionTarget h

theorem reciprocal_of_accepted {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (x y : α) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate reciprocalFormula = true) :
    Balanced I x y reciprocalOutput.1 reciprocalTarget.1 ∧
      Balanced I x y reciprocalOutput.2.1 reciprocalTarget.2.1 ∧
      Balanced I x y reciprocalOutput.2.2 reciprocalTarget.2.2 :=
  reciprocal_of_formula I x y (CubicCheckerCore.check_sound certificate reciprocalFormula h)

theorem division_of_accepted {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (x y : α) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate divisionFormula = true) :
    Balanced I x y divisionOutput.1 divisionTarget.1 ∧
      Balanced I x y divisionOutput.2.1 divisionTarget.2.1 ∧
      Balanced I x y divisionOutput.2.2 divisionTarget.2.2 :=
  division_of_formula I x y (CubicCheckerCore.check_sound certificate divisionFormula h)

end Concise.IncidenceReciprocalCoreDraft
