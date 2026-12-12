import NativeGaussianFractionPresentation
import NativeGaussianRationalField

/-! The fraction presentation determines every operation-preserving map from
its values on the old integer action quotient. The target operations below
are explicit parameters of a map-comparison theorem, not new axioms. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeGaussianFieldUniversality
open NativeGaussianRational NativeGaussianFractionPresentation

universe u

/-- No target algebraic laws are needed: generation alone gives uniqueness. -/
theorem maps_ext {Target : Type u} (plus times : Target → Target → Target)
    (inverse : Target → Target) (f g : Scalar → Target)
    (f_add : ∀ a b, f (add a b) = plus (f a) (f b))
    (f_mul : ∀ a b, f (mul a b) = times (f a) (f b))
    (f_inv : ∀ a, f (inv a) = inverse (f a))
    (g_add : ∀ a b, g (add a b) = plus (g a) (g b))
    (g_mul : ∀ a b, g (mul a b) = times (g a) (g b))
    (g_inv : ∀ a, g (inv a) = inverse (g a))
    (hi : ∀ a : NativeDatumGaussianQuotient.Scalar, f (embed a) = g (embed a)) :
    f = g := by
  apply funext
  apply generated_induction (fun a => f a = g a) hi
  · intro a b ha hb
    rw [f_add,g_add,ha,hb]
  · intro a b ha hb
    rw [f_mul,g_mul,ha,hb]
  · intro a ha
    rw [f_inv,g_inv,ha]

/-- Evaluation into any proposed target is determined recursively. -/
def evaluateInto {Target : Type u} (integer : NativeDatumGaussianQuotient.Scalar → Target)
    (plus times : Target → Target → Target) (inverse : Target → Target) :
    Expression → Target
  | .integer a => integer a
  | .add a b => plus (evaluateInto integer plus times inverse a) (evaluateInto integer plus times inverse b)
  | .mul a b => times (evaluateInto integer plus times inverse a) (evaluateInto integer plus times inverse b)
  | .inverse a => inverse (evaluateInto integer plus times inverse a)

theorem map_evaluate {Target : Type u} (plus times : Target → Target → Target)
    (inverse : Target → Target) (f : Scalar → Target)
    (f_add : ∀ a b, f (add a b) = plus (f a) (f b))
    (f_mul : ∀ a b, f (mul a b) = times (f a) (f b))
    (f_inv : ∀ a, f (inv a) = inverse (f a)) (e : Expression) :
    f (evaluate e) = evaluateInto (fun a => f (embed a)) plus times inverse e := by
  induction e with
  | integer a => rfl
  | add a b ha hb => exact (f_add _ _).trans (by rw [ha,hb]; rfl)
  | mul a b ha hb => exact (f_mul _ _).trans (by rw [ha,hb]; rfl)
  | inverse a ha => exact (f_inv _).trans (by rw [ha]; rfl)

theorem map_quote {Target : Type u} (plus times : Target → Target → Target)
    (inverse : Target → Target) (f : Scalar → Target)
    (f_add : ∀ a b, f (add a b) = plus (f a) (f b))
    (f_mul : ∀ a b, f (mul a b) = times (f a) (f b))
    (f_inv : ∀ a, f (inv a) = inverse (f a)) (a : Scalar) :
    f a = evaluateInto (fun z => f (embed z)) plus times inverse (quote a) := by
  rw [← map_evaluate plus times inverse f f_add f_mul f_inv,evaluate_quote]

end Concise.NativeGaussianFieldUniversality
