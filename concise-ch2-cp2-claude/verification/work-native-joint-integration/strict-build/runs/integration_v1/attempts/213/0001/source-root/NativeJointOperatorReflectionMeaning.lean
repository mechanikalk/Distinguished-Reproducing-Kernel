import NativeJointOperatorReflectionQuotient
import NativeJointOperatorScalarsMeaning

/-! The exact existing pair reflection (x,y) ↦ (x,-y) anticommutes with
Jδ(x,y)=(-δ star y,δ star x). Thus operator conjugation is derived for the
actual companion construction, not supplied as a scalar law. The coordinates,
point group and ComplexInterpretation remain explicit in this source bridge. -/
namespace Concise.NativeJointOperatorReflectionMeaning
open NativeJointTypedMeaning NativeJointScalarReflectionSemantics
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
open NativeJointOperatorScalarsMeaning
universe u
variable {Scalar : Type u}

def pointReflection (ops : ScalarOps Scalar) (x : Scalar × Scalar) : Scalar × Scalar :=
  (x.1, ops.neg x.2)

def actualReflection (ops : ScalarOps Scalar) (I : ComplexInterpretation ops)
    (delta : Scalar) (hdelta : ops.mul delta (ops.star delta) = ops.one) :
    Reflection (pointGroup ops I) (actualQuarterTurn ops I delta hdelta) where
  act := pointReflection ops
  additive := by
    intro x y
    apply Prod.ext
    · rfl
    · change ops.neg (ops.add x.2 y.2) = ops.add (ops.neg x.2) (ops.neg y.2)
      exact congrArg (fun p : Scalar × Scalar => p.2) ((pointGroup ops I).neg_add_eq x y)
  involutive := by
    intro x
    apply Prod.ext
    · rfl
    · change ops.neg (ops.neg x.2) = x.2
      exact congrArg (fun p : Scalar × Scalar => p.2) ((pointGroup ops I).neg_neg x)
  anti_commute := by
    intro x
    apply Prod.ext
    · change ops.neg (ops.mul delta (ops.star x.2)) =
        ops.neg (ops.neg (ops.mul delta (ops.star (ops.neg x.2))))
      apply I.injective
      simp only [I.map_neg, I.map_mul, I.map_star, star_neg, neg_neg, mul_neg]
    · rfl

def canonicalReflection (ops : ScalarOps Scalar) (I : ComplexInterpretation ops) :
    Reflection (pointGroup ops I) (canonicalQuarterTurn ops I) :=
  actualReflection ops I ops.one (phase_one_unit ops I)

/-- K and J are the exact point maps; the anticommutation is proved. -/
theorem actual_reflection_anticommutes (ops : ScalarOps Scalar) (I : ComplexInterpretation ops)
    (delta : Scalar) (hdelta : ops.mul delta (ops.star delta) = ops.one) (x : Scalar × Scalar) :
    pointReflection ops (NativeJointQuarterTurnMeaning.QuarterTurn ops delta x) =
      NativeJointQuarterTurnMeaning.PointNeg ops
        (NativeJointQuarterTurnMeaning.QuarterTurn ops delta (pointReflection ops x)) :=
  (actualReflection ops I delta hdelta).anti_commute x

def operatorConjugate (ops : ScalarOps Scalar) (I : ComplexInterpretation ops) :
    OperatorScalar ops I → OperatorScalar ops I :=
  NativeJointOperatorReflectionQuotient.star (pointGroup ops I) (canonicalQuarterTurn ops I)
    (canonicalReflection ops I)

theorem operator_conjugate_involutive (ops : ScalarOps Scalar) (I : ComplexInterpretation ops)
    (a : OperatorScalar ops I) : operatorConjugate ops I (operatorConjugate ops I a) = a :=
  NativeJointOperatorReflectionQuotient.star_involutive _ _ _ a

theorem operator_conjugate_action (ops : ScalarOps Scalar) (I : ComplexInterpretation ops)
    (a : OperatorScalar ops I) (x : Scalar × Scalar) :
    NativeJointOperatorScalarsQuotient.act (pointGroup ops I) (canonicalQuarterTurn ops I)
        (operatorConjugate ops I a) x =
      pointReflection ops (NativeJointOperatorScalarsQuotient.act (pointGroup ops I)
        (canonicalQuarterTurn ops I) a (pointReflection ops x)) :=
  NativeJointOperatorReflectionQuotient.star_action _ _ _ a x

theorem operator_conjugate_imag (ops : ScalarOps Scalar) (I : ComplexInterpretation ops) :
    operatorConjugate ops I
        (NativeJointOperatorScalarsQuotient.imag (pointGroup ops I) (canonicalQuarterTurn ops I)) =
      NativeJointOperatorScalarsQuotient.neg (pointGroup ops I) (canonicalQuarterTurn ops I)
        (NativeJointOperatorScalarsQuotient.imag (pointGroup ops I) (canonicalQuarterTurn ops I)) :=
  NativeJointOperatorReflectionQuotient.star_imag _ _ _

end Concise.NativeJointOperatorReflectionMeaning
