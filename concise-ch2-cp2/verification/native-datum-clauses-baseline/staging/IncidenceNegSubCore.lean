import Init
import Concise.IncidenceCertificateCore

/-!
Finite signed-coefficient certificates for the existing literal negation and
subtraction incidence trees. All computations and checker proofs remain in
Init and the checked constructive cores. Generic semantic laws are explicit
interpretation parameters; this does not eliminate Nat or Lean's kernel rules.
-/
namespace Concise.IncidenceNegSubCoreDraft

open IncidenceCertificateCore

def negationOutput := eval symbolicFrame negConstruction
def subtractionOutput := eval symbolicFrame subConstruction
def negationTarget : Triple SignedPolynomial := (sOne, sSub sZero sX, sZero)
def subtractionTarget : Triple SignedPolynomial := (sOne, sSub sX sY, sZero)

def negationFormula := tripleFormula negationOutput negationTarget
def subtractionFormula := tripleFormula subtractionOutput subtractionTarget
def negationCertificate := tripleCertificate negationOutput negationTarget
def subtractionCertificate := tripleCertificate subtractionOutput subtractionTarget

/-- Kernel computation checks the coefficient leaves of the actual AST output. -/
theorem negation_accepted :
    CubicCheckerCore.check negationCertificate negationFormula = true := by decide

theorem subtraction_accepted :
    CubicCheckerCore.check subtractionCertificate subtractionFormula = true := by decide

/-- Formula truth can be supplied by either sound checker bridge; it does not
require decoding an inherited code into a particular core proof tree. -/
theorem negation_of_formula {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (x y : α) (h : CubicCheckerCore.Holds negationFormula) :
    Balanced I x y negationOutput.1 negationTarget.1 ∧
      Balanced I x y negationOutput.2.1 negationTarget.2.1 ∧
      Balanced I x y negationOutput.2.2 negationTarget.2.2 :=
  triple_of_truth I x y negationOutput negationTarget h

theorem subtraction_of_formula {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (x y : α) (h : CubicCheckerCore.Holds subtractionFormula) :
    Balanced I x y subtractionOutput.1 subtractionTarget.1 ∧
      Balanced I x y subtractionOutput.2.1 subtractionTarget.2.1 ∧
      Balanced I x y subtractionOutput.2.2 subtractionTarget.2.2 :=
  triple_of_truth I x y subtractionOutput subtractionTarget h

theorem negation_of_accepted {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (x y : α) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate negationFormula = true) :
    Balanced I x y negationOutput.1 negationTarget.1 ∧
      Balanced I x y negationOutput.2.1 negationTarget.2.1 ∧
      Balanced I x y negationOutput.2.2 negationTarget.2.2 :=
  negation_of_formula I x y (CubicCheckerCore.check_sound certificate negationFormula h)

theorem subtraction_of_accepted {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (x y : α) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate subtractionFormula = true) :
    Balanced I x y subtractionOutput.1 subtractionTarget.1 ∧
      Balanced I x y subtractionOutput.2.1 subtractionTarget.2.1 ∧
      Balanced I x y subtractionOutput.2.2 subtractionTarget.2.2 :=
  subtraction_of_formula I x y (CubicCheckerCore.check_sound certificate subtractionFormula h)

theorem negation_certified {α : Type u} (I : PolynomialSemanticsCore.Interpretation α) (x y : α) :
    Balanced I x y negationOutput.1 negationTarget.1 ∧
      Balanced I x y negationOutput.2.1 negationTarget.2.1 ∧
      Balanced I x y negationOutput.2.2 negationTarget.2.2 :=
  negation_of_accepted I x y negationCertificate negation_accepted

theorem subtraction_certified {α : Type u} (I : PolynomialSemanticsCore.Interpretation α) (x y : α) :
    Balanced I x y subtractionOutput.1 subtractionTarget.1 ∧
      Balanced I x y subtractionOutput.2.1 subtractionTarget.2.1 ∧
      Balanced I x y subtractionOutput.2.2 subtractionTarget.2.2 :=
  subtraction_of_accepted I x y subtractionCertificate subtraction_accepted

end Concise.IncidenceNegSubCoreDraft
