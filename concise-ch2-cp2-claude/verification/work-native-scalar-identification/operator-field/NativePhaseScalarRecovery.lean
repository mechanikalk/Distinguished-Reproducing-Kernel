import NativeCompanionRationalAction

/-! Recover coordinate scalar multiplication from the full companion family.
The single phase-one J is anti-linear; -J_delta composed with J_one is exactly
coordinate multiplication by delta. Unit phases therefore give actual scalar
operators without identifying J_one itself with scalar i. -/
set_option maxHeartbeats 0
namespace Concise.NativePhaseScalarRecovery
open NativeGaussianRational
open NativeDatumPointGeometry

def scalarAction (a : Scalar) (x : Point) : Point := (mul a x.1,mul a x.2)

theorem scalarAction_one (x : Point) : scalarAction one x = x :=
  Prod.ext (one_mul _) (one_mul _)

theorem scalarAction_zero (x : Point) : scalarAction zero x = origin :=
  Prod.ext (zero_mul _) (zero_mul _)

theorem scalarAction_add (a b : Scalar) (x : Point) :
    scalarAction (add a b) x = pointAdd (scalarAction a x) (scalarAction b x) :=
  Prod.ext (add_mul _ _ _) (add_mul _ _ _)

theorem scalarAction_neg (a : Scalar) (x : Point) :
    scalarAction (neg a) x = pointNeg (scalarAction a x) :=
  Prod.ext (neg_mul _ _) (neg_mul _ _)

theorem scalarAction_mul (a b : Scalar) (x : Point) :
    scalarAction (mul a b) x = scalarAction a (scalarAction b x) :=
  Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)

theorem scalarAction_faithful (a b : Scalar)
    (h : ∀ x, scalarAction a x = scalarAction b x) : a = b := by
  have hh := congrArg Prod.fst (h firstAxis)
  change mul a one = mul b one at hh
  simpa only [mul_one] using hh

theorem scalarAction_inverse_left (a : Scalar) (ha : a ≠ zero) (x : Point) :
    scalarAction (inv a) (scalarAction a x) = x := by
  rw [← scalarAction_mul,inv_mul_cancel ha,scalarAction_one]

theorem scalarAction_inverse_right (a : Scalar) (ha : a ≠ zero) (x : Point) :
    scalarAction a (scalarAction (inv a) x) = x := by
  rw [← scalarAction_mul,mul_inv_cancel ha,scalarAction_one]

theorem companion_composition (delta epsilon : Scalar) (x : Point) :
    phaseCompanion delta (phaseCompanion epsilon x) =
      scalarAction (neg (mul delta (star epsilon))) x := by
  apply Prod.ext <;> apply Scalar.ext <;>
    simp only [phaseCompanion,scalarAction,neg,mul,star] <;> grind

theorem scalar_from_companions (delta : Scalar) (x : Point) :
    pointNeg (phaseCompanion delta (phaseCompanion one x)) = scalarAction delta x := by
  rw [companion_composition,star_one,mul_one,scalarAction_neg]
  exact pointGroup.neg_neg _

/-- Both constituent operations are the actual quarter-turn structures when
delta is a unit phase; its unit law is the native datum's phase predicate. -/
theorem scalar_from_unit_quarterTurns (delta : Scalar) (hdelta : PhaseUnit delta) (x : Point) :
    pointNeg ((phaseQuarterTurn delta hdelta).act (quarterTurn.act x)) = scalarAction delta x :=
  scalar_from_companions delta x

theorem imag_phase_unit : PhaseUnit imag := by
  change mul (star imag) imag = one
  rw [star_imag,neg_mul,imag_square,neg_neg]

/-- Coordinate i is recovered from two distinct phase companions. -/
theorem imaginary_from_companions (x : Point) :
    pointNeg ((phaseQuarterTurn imag imag_phase_unit).act (quarterTurn.act x)) =
      scalarImaginaryAction x := scalar_from_companions imag x

theorem companion_scalar_relation (delta a : Scalar) (x : Point) :
    phaseCompanion delta (scalarAction a x) = scalarAction (star a) (phaseCompanion delta x) := by
  apply Prod.ext <;> apply Scalar.ext <;>
    simp only [phaseCompanion,scalarAction,neg,mul,star] <;> grind

end Concise.NativePhaseScalarRecovery
