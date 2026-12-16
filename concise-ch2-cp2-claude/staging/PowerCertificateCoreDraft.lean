import Init
import Concise.IncidenceCertificateCore

/-!
A finite coefficient plan for one externally supplied natural exponent.
The base checks the literal constructed unit I. Every successor appends one
copy of the fixed multiplication coefficient certificate; no expanding power
polynomial is constructed. Soundness of program composition is a separate
semantic theorem. Nat recursion is retained, and no internal induction or
universal geometric exponentiation theorem is claimed.
-/
namespace Concise.PowerCertificateCoreDraft
open IncidenceCertificateCore

def unitOutput := eval symbolicFrame I
def unitTarget : Triple SignedPolynomial := (sOne, sOne, sZero)
def unitFormula := tripleFormula unitOutput unitTarget
def unitCertificate := tripleCertificate unitOutput unitTarget

theorem unit_accepted : CubicCheckerCore.check unitCertificate unitFormula = true := by decide

def formula : Nat → CubicCheckerCore.Formula
  | 0 => unitFormula
  | n + 1 => .conj (formula n) multiplicationFormula

def certificate : Nat → CubicCheckerCore.Proof
  | 0 => unitCertificate
  | n + 1 => .conj (certificate n) multiplicationCertificate

theorem certificate_infers (n : Nat) : CubicCheckerCore.infer (certificate n) = some (formula n) := by
  induction n with
  | zero => exact of_decide_eq_true unit_accepted
  | succ n ih =>
    exact CubicCheckerCore.infer_conj_of_infers ih (of_decide_eq_true multiplication_accepted)

theorem accepted (n : Nat) : CubicCheckerCore.check (certificate n) (formula n) = true :=
  CubicCheckerCore.check_of_infer _ _ (certificate_infers n)

/-- An exponent-zero plan is not an exponent-one plan. -/
theorem wrong_exponent_rejected : CubicCheckerCore.check (certificate 0) (formula 1) = false := by decide

theorem unit_of_formula {α : Type u} (J : PolynomialSemanticsCore.Interpretation α)
    (x y : α) (h : CubicCheckerCore.Holds unitFormula) :
    Balanced J x y unitOutput.1 unitTarget.1 ∧
      Balanced J x y unitOutput.2.1 unitTarget.2.1 ∧
      Balanced J x y unitOutput.2.2 unitTarget.2.2 :=
  triple_of_truth J x y unitOutput unitTarget h

/-- Structural formula size, including all arithmetic leaves. -/
def formulaSize : CubicCheckerCore.Formula → Nat
  | .equal _ _ => 1
  | .conj a b => formulaSize a + formulaSize b + 1

/-- Composition adds one fixed multiplication claim per successor. -/
theorem formula_size (n : Nat) :
    formulaSize (formula n) = formulaSize unitFormula + n * (formulaSize multiplicationFormula + 1) := by
  induction n with
  | zero =>
    exact ((congrArg (fun k => formulaSize unitFormula + k)
      (Nat.zero_mul (formulaSize multiplicationFormula + 1))).trans
        (Nat.add_zero (formulaSize unitFormula))).symm
  | succ n ih =>
    exact (congrArg (fun k => k + formulaSize multiplicationFormula + 1) ih).trans
      ((Nat.add_assoc _ _ _).trans
        ((Nat.add_assoc _ _ _).trans
          (congrArg (fun k => formulaSize unitFormula + k)
            (Nat.succ_mul n (formulaSize multiplicationFormula + 1)).symm)))

end Concise.PowerCertificateCoreDraft
