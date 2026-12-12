import NativeHyperbolicKernelPositive
import NativeJointOperatorScalarsCore

/-! The noncompact finite section carrier is constructed from actual native
kernel rows with ball centers, modulo equality of their response on the ball.
The group and scalar action below are proved, not supplied as model laws. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeHyperbolicSectionCarrier
open NativeGaussianRational (Scalar)
open NativeDatumPointGeometry (Point)
open NativeDatumKernelDomain (Ball)
open NativeHyperbolicKernelPositive (kernel)

abbrev BallPoint := {z : Point // Ball z}
abbrev Row := Scalar × BallPoint

def erase (rows : List Row) : List NativeHyperbolicFiniteGram.Row :=
  rows.map (fun r => (r.1,r.2.val))

theorem erase_ball (rows : List Row) : ∀ r ∈ erase rows, Ball r.2 := by
  intro r hr
  obtain ⟨s,_,hs⟩ := List.mem_map.mp hr
  cases hs
  exact s.2.property

def response (rows : List Row) (z : BallPoint) : Scalar :=
  NativeHyperbolicKernelPositive.rowsSection (erase rows) z.val

theorem response_nil (z : BallPoint) : response [] z = 0 := rfl
theorem response_cons (r : Row) (rows : List Row) (z : BallPoint) :
    response (r::rows) z = r.1 * kernel z.val r.2.val + response rows z := rfl

theorem response_append (a b : List Row) (z : BallPoint) :
    response (a++b) z = response a z + response b z := by
  induction a with
  | nil => simp only [List.nil_append,response_nil]; grind
  | cons r a ih => rw [List.cons_append,response_cons,response_cons,ih]; grind

def scaleRows (s : Scalar) (rows : List Row) : List Row :=
  rows.map (fun r => (s*r.1,r.2))

theorem response_scale (s : Scalar) (rows : List Row) (z : BallPoint) :
    response (scaleRows s rows) z = s * response rows z := by
  induction rows with
  | nil => change (0 : Scalar) = s*0; grind
  | cons r rows ih =>
    change (s*r.1)*kernel z.val r.2.val + response (scaleRows s rows) z =
      s*(r.1*kernel z.val r.2.val + response rows z)
    rw [ih]
    grind

def rowSetoid : Setoid (List Row) where
  r a b := response a = response b
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩

def Section := Quotient rowSetoid
def ofRows (rows : List Row) : Section := Quotient.mk _ rows

def evaluate : Section → BallPoint → Scalar := Quotient.lift response (fun _ _ h => h)

theorem evaluate_ofRows (rows : List Row) : evaluate (ofRows rows) = response rows := rfl

theorem evaluate_injective (a b : Section) (h : evaluate a = evaluate b) : a=b := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b => exact Quotient.sound h

def zero : Section := ofRows []
def add : Section → Section → Section := Quotient.lift₂ (fun a b => ofRows (a++b))
  (fun a b c d h k => Quotient.sound (by
    funext z
    rw [response_append,response_append,congrFun h z,congrFun k z]))
def scale (s : Scalar) : Section → Section := Quotient.lift (fun a => ofRows (scaleRows s a))
  (fun a b h => Quotient.sound (by
    funext z
    rw [response_scale,response_scale,congrFun h z]))
def neg (a : Section) : Section := scale (-1) a

theorem evaluate_zero (z : BallPoint) : evaluate zero z = 0 := rfl

theorem evaluate_add (a b : Section) (z : BallPoint) :
    evaluate (add a b) z = evaluate a z + evaluate b z :=
  Quotient.inductionOn₂ a b (fun a b => response_append a b z)

theorem evaluate_scale (s : Scalar) (a : Section) (z : BallPoint) :
    evaluate (scale s a) z = s*evaluate a z :=
  Quotient.inductionOn a (fun a => response_scale s a z)

theorem add_assoc (a b c : Section) : add (add a b) c = add a (add b c) := by
  apply evaluate_injective
  funext z
  simp only [evaluate_add]
  grind

theorem add_comm (a b : Section) : add a b = add b a := by
  apply evaluate_injective
  funext z
  simp only [evaluate_add]
  grind

theorem zero_add (a : Section) : add zero a = a := by
  apply evaluate_injective
  funext z
  rw [evaluate_add,evaluate_zero]
  grind

theorem neg_add (a : Section) : add (neg a) a = zero := by
  apply evaluate_injective
  funext z
  rw [evaluate_add,neg,evaluate_scale,evaluate_zero]
  grind

def pointGroup : NativeJointOperatorScalarsCore.PointGroup Section where
  zero := zero
  add := add
  neg := neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add := neg_add

theorem scale_one (a : Section) : scale 1 a = a := by
  apply evaluate_injective
  funext z
  rw [evaluate_scale]
  grind

theorem scale_mul (s t : Scalar) (a : Section) : scale (s*t) a = scale s (scale t a) := by
  apply evaluate_injective
  funext z
  simp only [evaluate_scale]
  grind

theorem scale_add_scalar (s t : Scalar) (a : Section) : scale (s+t) a = add (scale s a) (scale t a) := by
  apply evaluate_injective
  funext z
  simp only [evaluate_scale,evaluate_add]
  grind

theorem scale_add (s : Scalar) (a b : Section) : scale s (add a b) = add (scale s a) (scale s b) := by
  apply evaluate_injective
  funext z
  simp only [evaluate_scale,evaluate_add]
  grind

def coherent (z : BallPoint) : Section := ofRows [(1,z)]

theorem evaluate_coherent (w z : BallPoint) : evaluate (coherent w) z = kernel z.val w.val := by
  change (1 : Scalar)*kernel z.val w.val+0=kernel z.val w.val
  grind

theorem ofRows_cons (r : Row) (rows : List Row) :
    ofRows (r::rows) = add (scale r.1 (coherent r.2)) (ofRows rows) := by
  apply evaluate_injective
  funext z
  rw [evaluate_add,evaluate_scale,evaluate_coherent]
  rfl

end Concise.NativeHyperbolicSectionCarrier
