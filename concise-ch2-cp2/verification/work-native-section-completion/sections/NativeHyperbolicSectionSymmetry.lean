import NativeHyperbolicBallSymmetry

/-! Actual kernel-row symmetries descend to the constructed noncompact sections.
The companion acts anti-linearly and returns after four applications; its square
is point parity, not negation of every section. Reflection is a linear involution. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeHyperbolicSectionSymmetry
open NativeGaussianRational (Scalar)
open NativeGaussianScalarAlgebra (star star_zero star_add star_mul star_involutive)
open NativeHyperbolicSectionCarrier
open NativeHyperbolicSectionPairing (pairing)

def turnRows (a : List Row) : List Row := a.map (fun r => (star r.1,NativeHyperbolicBallSymmetry.turn r.2))
def reflectRows (a : List Row) : List Row := a.map (fun r => (r.1,NativeHyperbolicBallSymmetry.reflect r.2))

theorem response_turn (a : List Row) (z : BallPoint) :
    response (turnRows a) (NativeHyperbolicBallSymmetry.turn z) = star (response a z) := by
  induction a with
  | nil => exact star_zero.symm
  | cons r a ih =>
    change star r.1 * NativeHyperbolicKernelPositive.kernel
      (NativeHyperbolicBallSymmetry.turn z).val (NativeHyperbolicBallSymmetry.turn r.2).val +
      response (turnRows a) (NativeHyperbolicBallSymmetry.turn z) = star (response (r::a) z)
    rw [NativeHyperbolicBallSymmetry.kernel_turn,ih,response_cons,star_add,star_mul]

theorem response_reflect (a : List Row) (z : BallPoint) :
    response (reflectRows a) (NativeHyperbolicBallSymmetry.reflect z) = response a z := by
  induction a with
  | nil => rfl
  | cons r a ih =>
    change r.1 * NativeHyperbolicKernelPositive.kernel
      (NativeHyperbolicBallSymmetry.reflect z).val (NativeHyperbolicBallSymmetry.reflect r.2).val +
      response (reflectRows a) (NativeHyperbolicBallSymmetry.reflect z) = response (r::a) z
    rw [NativeHyperbolicBallSymmetry.kernel_reflect,ih,response_cons]

def turn : Section → Section := Quotient.lift (fun a => ofRows (turnRows a))
  (fun a b h => Quotient.sound (by
    funext z
    rw [← NativeHyperbolicBallSymmetry.turn_turnInv z,response_turn,response_turn,congrFun h]))

def reflect : Section → Section := Quotient.lift (fun a => ofRows (reflectRows a))
  (fun a b h => Quotient.sound (by
    funext z
    rw [← NativeHyperbolicBallSymmetry.reflect_involutive z,response_reflect,response_reflect,congrFun h]))

theorem evaluate_turn (a : Section) (z : BallPoint) :
    evaluate (turn a) (NativeHyperbolicBallSymmetry.turn z) = star (evaluate a z) :=
  Quotient.inductionOn a (fun a => response_turn a z)

theorem evaluate_reflect (a : Section) (z : BallPoint) :
    evaluate (reflect a) (NativeHyperbolicBallSymmetry.reflect z) = evaluate a z :=
  Quotient.inductionOn a (fun a => response_reflect a z)

theorem turn_add (a b : Section) : turn (add a b) = add (turn a) (turn b) := by
  apply evaluate_injective
  funext z
  rw [← NativeHyperbolicBallSymmetry.turn_turnInv z,evaluate_add,evaluate_turn,
    evaluate_turn,evaluate_turn,evaluate_add,star_add]

theorem turn_scale (s : Scalar) (a : Section) : turn (scale s a) = scale (star s) (turn a) := by
  apply evaluate_injective
  funext z
  rw [← NativeHyperbolicBallSymmetry.turn_turnInv z,evaluate_scale,evaluate_turn,
    evaluate_turn,evaluate_scale,star_mul]

theorem reflect_add (a b : Section) : reflect (add a b) = add (reflect a) (reflect b) := by
  apply evaluate_injective
  funext z
  rw [← NativeHyperbolicBallSymmetry.reflect_involutive z,evaluate_add,evaluate_reflect,
    evaluate_reflect,evaluate_reflect,evaluate_add]

theorem reflect_scale (s : Scalar) (a : Section) : reflect (scale s a) = scale s (reflect a) := by
  apply evaluate_injective
  funext z
  rw [← NativeHyperbolicBallSymmetry.reflect_involutive z,evaluate_scale,evaluate_reflect,
    evaluate_reflect,evaluate_scale]

theorem turn_four_returns (a : Section) : turn (turn (turn (turn a))) = a := by
  apply evaluate_injective
  funext z
  calc
    evaluate (turn (turn (turn (turn a)))) z = evaluate (turn (turn (turn (turn a))))
      (NativeHyperbolicBallSymmetry.turn (NativeHyperbolicBallSymmetry.turn
        (NativeHyperbolicBallSymmetry.turn (NativeHyperbolicBallSymmetry.turn z)))) :=
      congrArg _ (NativeHyperbolicBallSymmetry.turn_four_returns z).symm
    _ = evaluate a z := by rw [evaluate_turn,evaluate_turn,evaluate_turn,evaluate_turn,star_involutive,star_involutive]

theorem reflect_involutive (a : Section) : reflect (reflect a) = a := by
  apply evaluate_injective
  funext z
  calc
    evaluate (reflect (reflect a)) z = evaluate (reflect (reflect a))
      (NativeHyperbolicBallSymmetry.reflect (NativeHyperbolicBallSymmetry.reflect z)) :=
      congrArg _ (NativeHyperbolicBallSymmetry.reflect_involutive z).symm
    _ = evaluate a z := by rw [evaluate_reflect,evaluate_reflect]

theorem turn_coherent (z : BallPoint) : turn (coherent z) = coherent (NativeHyperbolicBallSymmetry.turn z) := by
  change ofRows [(star 1,NativeHyperbolicBallSymmetry.turn z)] = _
  rw [NativeGaussianScalarAlgebra.star_one]
  rfl

theorem reflect_coherent (z : BallPoint) : reflect (coherent z) = coherent (NativeHyperbolicBallSymmetry.reflect z) := rfl

theorem gram_turn (a b : List Row) :
    NativeHyperbolicGramAlgebra.gram (erase (turnRows a)) (erase (turnRows b)) =
      star (NativeHyperbolicGramAlgebra.gram (erase a) (erase b)) := by
  induction a with
  | nil => exact star_zero.symm
  | cons r a ih =>
    change star (star r.1)*response (turnRows b) (NativeHyperbolicBallSymmetry.turn r.2) +
      NativeHyperbolicGramAlgebra.gram (erase (turnRows a)) (erase (turnRows b)) =
      star (star r.1*response b r.2+NativeHyperbolicGramAlgebra.gram (erase a) (erase b))
    rw [response_turn,ih,star_add,star_mul]

theorem gram_reflect (a b : List Row) :
    NativeHyperbolicGramAlgebra.gram (erase (reflectRows a)) (erase (reflectRows b)) =
      NativeHyperbolicGramAlgebra.gram (erase a) (erase b) := by
  induction a with
  | nil => rfl
  | cons r a ih =>
    change star r.1*response (reflectRows b) (NativeHyperbolicBallSymmetry.reflect r.2) +
      NativeHyperbolicGramAlgebra.gram (erase (reflectRows a)) (erase (reflectRows b)) =
      star r.1*response b r.2+NativeHyperbolicGramAlgebra.gram (erase a) (erase b)
    rw [response_reflect,ih]

theorem pairing_turn (a b : Section) : pairing (turn a) (turn b) = star (pairing a b) :=
  Quotient.inductionOn₂ a b (fun a b => gram_turn a b)

theorem pairing_reflect (a b : Section) : pairing (reflect a) (reflect b) = pairing a b :=
  Quotient.inductionOn₂ a b (fun a b => gram_reflect a b)

end Concise.NativeHyperbolicSectionSymmetry
