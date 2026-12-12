import NativeHyperbolicSectionCarrier
import NativeHyperbolicGramAlgebra

/-! The native noncompact finite Gram form descends to actual ball-response
sections. Its Hermitian, sesquilinear and reproducing laws are derived, and
reproduction determines it uniquely on the constructed finite carrier. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeHyperbolicSectionPairing
open NativeGaussianRational (Scalar ofRat)
open NativeGaussianScalarAlgebra (star)
open NativeHyperbolicSectionCarrier
open NativeHyperbolicGramAlgebra (gram)

 theorem erase_append (a b : List Row) : erase (a++b) = erase a++erase b := List.map_append _ _
 theorem erase_scale (s : Scalar) (a : List Row) :
    erase (scaleRows s a) = NativeHyperbolicGramAlgebra.scaleRows s (erase a) := by
  induction a with
  | nil => rfl
  | cons r a ih => exact congrArg (List.cons (s*r.1,r.2.val)) ih

 theorem gram_congr_right (a b c : List Row) (h : response b = response c) :
    gram (erase a) (erase b) = gram (erase a) (erase c) := by
  induction a with
  | nil => rfl
  | cons r a ih =>
    change star r.1 * response b r.2 + gram (erase a) (erase b) =
      star r.1 * response c r.2 + gram (erase a) (erase c)
    rw [congrFun h r.2,ih]

 theorem gram_congr_left (a b c : List Row) (h : response a = response b) :
    gram (erase a) (erase c) = gram (erase b) (erase c) := by
  rw [← NativeHyperbolicGramAlgebra.gram_hermitian,
    ← NativeHyperbolicGramAlgebra.gram_hermitian (erase c) (erase b),gram_congr_right c a b h]

 def pairing : Section → Section → Scalar := Quotient.lift₂
  (fun a b => gram (erase a) (erase b))
  (fun a b c d h k => (gram_congr_left a c b h).trans (gram_congr_right c b d k))

 theorem pairing_ofRows (a b : List Row) : pairing (ofRows a) (ofRows b) = gram (erase a) (erase b) := rfl

 theorem pairing_hermitian (a b : Section) : star (pairing a b) = pairing b a :=
  Quotient.inductionOn₂ a b (fun a b => NativeHyperbolicGramAlgebra.gram_hermitian (erase a) (erase b))

 theorem pairing_zero_left (a : Section) : pairing zero a = 0 :=
  Quotient.inductionOn a (fun _ => rfl)

 theorem pairing_zero_right (a : Section) : pairing a zero = 0 := by
  rw [← pairing_hermitian,pairing_zero_left,NativeGaussianScalarAlgebra.star_zero]

 theorem pairing_add_left (a b c : Section) : pairing (add a b) c = pairing a c+pairing b c := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      induction c using Quotient.inductionOn with
      | h c =>
        change gram (erase (a++b)) (erase c) = gram (erase a) (erase c)+gram (erase b) (erase c)
        rw [erase_append,NativeHyperbolicGramAlgebra.gram_append_left]

 theorem pairing_scale_left (s : Scalar) (a b : Section) :
    pairing (scale s a) b = star s*pairing a b := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      change gram (erase (scaleRows s a)) (erase b) = star s*gram (erase a) (erase b)
      rw [erase_scale,NativeHyperbolicGramAlgebra.gram_scale_left]

 theorem pairing_add_right (a b c : Section) : pairing a (add b c) = pairing a b+pairing a c := by
  rw [← pairing_hermitian, pairing_add_left,NativeGaussianScalarAlgebra.star_add,
    pairing_hermitian,pairing_hermitian]

 theorem pairing_scale_right (s : Scalar) (a b : Section) : pairing a (scale s b) = s*pairing a b := by
  rw [← pairing_hermitian,pairing_scale_left,NativeGaussianScalarAlgebra.star_mul,
    NativeGaussianScalarAlgebra.star_involutive,pairing_hermitian]

 theorem reproducing (z : BallPoint) (a : Section) : pairing (coherent z) a = evaluate a z := by
  induction a using Quotient.inductionOn with
  | h a =>
    change gram [(1,z.val)] (erase a) = response a z
    rw [NativeHyperbolicGramAlgebra.gram_singleton_left,NativeGaussianScalarAlgebra.star_one]
    change (1 : Scalar)*response a z=response a z
    grind

 theorem kernel_gram (z w : BallPoint) : pairing (coherent z) (coherent w) =
    NativeHyperbolicKernelPositive.kernel z.val w.val := by
  rw [reproducing,evaluate_coherent]

 theorem pairing_positive (a : Section) : ∃ e : Rat,0 ≤ e ∧ pairing a a = ofRat e :=
  Quotient.inductionOn a (fun a => NativeHyperbolicGramAlgebra.gram_positive (erase a) (erase_ball a))

 theorem pairing_unique (B : Section → Section → Scalar)
    (hadd : ∀ a b c,B (add a b) c = B a c+B b c)
    (hscale : ∀ s a b,B (scale s a) b = star s*B a b)
    (hreproduce : ∀ z a,B (coherent z) a = evaluate a z) : B=pairing := by
  have hz : ∀ a,B zero a=0 := by
    intro a
    have h := hadd zero zero a
    rw [zero_add] at h
    grind
  funext a b
  induction a using Quotient.inductionOn with
  | h a =>
    induction a with
    | nil => exact (hz b).trans (pairing_zero_left b).symm
    | cons r a ih =>
      change B (ofRows a) b = pairing (ofRows a) b at ih
      change B (ofRows (r::a)) b = pairing (ofRows (r::a)) b
      rw [ofRows_cons,hadd,hscale,hreproduce,pairing_add_left,pairing_scale_left,reproducing,ih]

end Concise.NativeHyperbolicSectionPairing
