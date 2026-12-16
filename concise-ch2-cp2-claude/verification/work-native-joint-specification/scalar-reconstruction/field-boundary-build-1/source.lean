import NativeJointOperatorScalarsCounterexample
import NativeJointOperatorScalarsQuotient

/-! A nonzero nonunit in the actual operator quotient, not merely its word
presentation. Thus point-group and quarter-turn laws do not entail a field. -/
namespace Concise.NativeJointOperatorFieldBoundary
open NativeJointOperatorScalarsCore NativeJointOperatorScalarsCounterexample
namespace Q := NativeJointOperatorScalarsQuotient

theorem two_ne_zero : ¬ ScalarWord.Equivalent lattice latticeQuarterTurn two .zero := by
  intro h
  have hz := congrArg Prod.fst (h (1, 0))
  exact (by decide : (2 : Int) ≠ 0) hz

def quotientTwo : Q.Scalar lattice latticeQuarterTurn := Q.ofWord lattice latticeQuarterTurn two

theorem quotient_two_ne_zero : quotientTwo ≠ Q.zero lattice latticeQuarterTurn := by
  intro h
  exact two_ne_zero (Quotient.exact h)

theorem quotient_two_has_no_inverse :
    ¬ ∃ a : Q.Scalar lattice latticeQuarterTurn,
      Q.mul lattice latticeQuarterTurn quotientTwo a = Q.one lattice latticeQuarterTurn := by
  rintro ⟨a, ha⟩
  induction a using Quotient.inductionOn with
  | h a => exact two_has_no_generated_inverse ⟨a, Quotient.exact ha⟩

theorem nonzero_nonunit_exists :
    ∃ a : Q.Scalar lattice latticeQuarterTurn,
      a ≠ Q.zero lattice latticeQuarterTurn ∧
      ¬ ∃ b, Q.mul lattice latticeQuarterTurn a b = Q.one lattice latticeQuarterTurn :=
  ⟨quotientTwo, quotient_two_ne_zero, quotient_two_has_no_inverse⟩

end Concise.NativeJointOperatorFieldBoundary
