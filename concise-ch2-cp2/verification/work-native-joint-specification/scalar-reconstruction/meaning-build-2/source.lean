import NativeJointOperatorScalarsQuotient
import NativeJointQuarterTurnMeaning

/-! Connection to the exact certificate-derived companion quarter-turn.
The operator-scalar construction itself imports only Init. This bridge retains
ComplexInterpretation to justify the existing point-addition group and the
already certified J; it does not claim those foundational inputs are derived. -/
namespace Concise.NativeJointOperatorScalarsMeaning
open NativeJointTypedMeaning NativeJointScalarReflectionSemantics
open NativeJointOperatorScalarsCore
universe u
variable {Scalar : Type u}

def pointGroup (ops : ScalarOps Scalar) (I : ComplexInterpretation ops) : PointGroup (Scalar × Scalar) where
  zero := (ops.zero, ops.zero)
  add := NativeJointQuarterTurnMeaning.PointAdd ops
  neg := NativeJointQuarterTurnMeaning.PointNeg ops
  add_assoc := by
    intro a b c
    apply Prod.ext <;> apply I.injective <;>
      simp only [NativeJointQuarterTurnMeaning.PointAdd, I.map_add, _root_.add_assoc]
  add_comm := by
    intro a b
    apply Prod.ext <;> apply I.injective <;>
      simp only [NativeJointQuarterTurnMeaning.PointAdd, I.map_add, _root_.add_comm]
  zero_add := by
    intro a
    apply Prod.ext <;> apply I.injective <;>
      simp only [NativeJointQuarterTurnMeaning.PointAdd, I.map_add, I.map_zero, _root_.zero_add]
  neg_add := by
    intro a
    apply Prod.ext <;> apply I.injective <;>
      simp only [NativeJointQuarterTurnMeaning.PointAdd, NativeJointQuarterTurnMeaning.PointNeg,
        I.map_add, I.map_neg, I.map_zero, _root_.neg_add_cancel]

def actualQuarterTurn (ops : ScalarOps Scalar) (I : ComplexInterpretation ops)
    (delta : Scalar) (hdelta : ops.mul delta (ops.star delta) = ops.one) :
    QuarterTurn (pointGroup ops I) where
  act := NativeJointQuarterTurnMeaning.QuarterTurn ops delta
  additive := NativeJointQuarterTurnMeaning.additive ops I delta
  square := fun x => NativeJointQuarterTurnMeaning.square ops I delta x hdelta

theorem phase_one_unit (ops : ScalarOps Scalar) (I : ComplexInterpretation ops) :
    ops.mul ops.one (ops.star ops.one) = ops.one := by
  apply I.injective
  simp only [I.map_mul, I.map_star, I.map_one, star_one, one_mul]

def canonicalQuarterTurn (ops : ScalarOps Scalar) (I : ComplexInterpretation ops) :
    QuarterTurn (pointGroup ops I) := actualQuarterTurn ops I ops.one (phase_one_unit ops I)

theorem point_nonzero (ops : ScalarOps Scalar) (I : ComplexInterpretation ops) :
    (ops.one, ops.zero) ≠ (pointGroup ops I).zero := by
  intro h
  have h' := congrArg (fun p : Scalar × Scalar => I.readout p.1) h
  change I.readout ops.one = I.readout ops.zero at h'
  rw [I.map_one, I.map_zero] at h'
  exact one_ne_zero h'

/-- A scalar root is available in the new operator presentation, from the exact J.
It is not a scalar-root certificate in the unchanged original scalar sort. -/
theorem actual_operator_imaginary_unit (ops : ScalarOps Scalar) (I : ComplexInterpretation ops) :
    ∃ a : ScalarWord, ScalarWord.Equivalent (pointGroup ops I) (canonicalQuarterTurn ops I)
      (.mul a a) (.neg .one) :=
  ScalarWord.exists_square_neg_one (pointGroup ops I) (canonicalQuarterTurn ops I)

theorem actual_operator_scalars_nontrivial (ops : ScalarOps Scalar) (I : ComplexInterpretation ops) :
    ¬ ScalarWord.Equivalent (pointGroup ops I) (canonicalQuarterTurn ops I) .zero .one :=
  ScalarWord.zero_ne_one (pointGroup ops I) (canonicalQuarterTurn ops I) _ (point_nonzero ops I)

/-- The generator's action is precisely the previously checked quarter-turn. -/
theorem actual_generator_action (ops : ScalarOps Scalar) (I : ComplexInterpretation ops)
    (x : Scalar × Scalar) :
    ScalarWord.act (pointGroup ops I) (canonicalQuarterTurn ops I) .imag x =
      NativeJointQuarterTurnMeaning.QuarterTurn ops ops.one x := rfl

/-- The actual quotient of generated actions, not the original scalar sort. -/
def OperatorScalar (ops : ScalarOps Scalar) (I : ComplexInterpretation ops) :=
  NativeJointOperatorScalarsQuotient.Scalar (pointGroup ops I) (canonicalQuarterTurn ops I)

theorem actual_quotient_imaginary_unit (ops : ScalarOps Scalar) (I : ComplexInterpretation ops) :
    ∃ a : OperatorScalar ops I,
      NativeJointOperatorScalarsQuotient.mul (pointGroup ops I) (canonicalQuarterTurn ops I) a a =
      NativeJointOperatorScalarsQuotient.neg (pointGroup ops I) (canonicalQuarterTurn ops I)
        (NativeJointOperatorScalarsQuotient.one (pointGroup ops I) (canonicalQuarterTurn ops I)) :=
  NativeJointOperatorScalarsQuotient.exists_square_neg_one (pointGroup ops I) (canonicalQuarterTurn ops I)

theorem actual_quotient_nontrivial (ops : ScalarOps Scalar) (I : ComplexInterpretation ops) :
    NativeJointOperatorScalarsQuotient.zero (pointGroup ops I) (canonicalQuarterTurn ops I) ≠
      NativeJointOperatorScalarsQuotient.one (pointGroup ops I) (canonicalQuarterTurn ops I) :=
  NativeJointOperatorScalarsQuotient.zero_ne_one (pointGroup ops I) (canonicalQuarterTurn ops I) _ (point_nonzero ops I)

theorem actual_quotient_generator_action (ops : ScalarOps Scalar) (I : ComplexInterpretation ops)
    (x : Scalar × Scalar) :
    NativeJointOperatorScalarsQuotient.act (pointGroup ops I) (canonicalQuarterTurn ops I)
        (NativeJointOperatorScalarsQuotient.imag (pointGroup ops I) (canonicalQuarterTurn ops I)) x =
      NativeJointQuarterTurnMeaning.QuarterTurn ops ops.one x := rfl

end Concise.NativeJointOperatorScalarsMeaning
