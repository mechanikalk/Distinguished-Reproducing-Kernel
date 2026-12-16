/-! Algebraic interface for a candidate countermodel. -/
set_option autoImplicit false
set_option genInjectivity false
namespace Concise.TransverseLab

class Skew (F : Type) where
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  neg : F → F
  inv : F → F
  conj : F → F
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  inv_mul : ∀ a, a ≠ zero → mul (inv a) a = one
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  conj_add : ∀ a b, conj (add a b) = add (conj a) (conj b)
  conj_mul : ∀ a b, conj (mul a b) = mul (conj b) (conj a)
  conj_conj : ∀ a, conj (conj a) = a
  one_ne_zero : one ≠ zero
  dec : ∀ a b : F, a = b ∨ a ≠ b
  normal : ∀ b, mul b (conj b) = mul (conj b) b
  normalize : ∀ b, ∃ q, conj q = q ∧ (∀ x, mul q x = mul x q) ∧
    mul (mul q q) (add one (mul b (conj b))) = one
  roots : ∀ a, ∃ x, mul x x = a

end Concise.TransverseLab
