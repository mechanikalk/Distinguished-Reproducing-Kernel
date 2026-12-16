import HamiltonRoots
import OrderLine
import ReturnTransverseLabField

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
namespace Concise.Hamilton
open Concise.ClaudeModel Concise.ClaudeModel.Fld

open Concise.TransverseLab
open Concise.FieldModel.Euclid

/-- All operations and every required law are supplied by the ground
field on four coordinates. -/
@[implicit_reducible]
def division {F : Type} [Fld F] (fix : ∀ a : F, a† = a)
    (signed : ∀ a : F, (∃ p, p*p = a) ∨ (∃ p, p*p = -a)) : Skew (H F) where
  zero := real 𝟘
  one := real 𝟙
  add := add
  mul := mul
  neg := neg
  inv := reciprocal
  conj := star
  add_assoc := h_add_assoc
  add_comm := h_add_comm
  add_zero := h_add_zero
  add_neg := h_add_neg
  mul_assoc := h_mul_assoc
  one_mul := h_one_mul
  mul_one := h_mul_one
  mul_add := h_mul_add
  add_mul := h_add_mul
  inv_mul := h_left fix
  mul_inv := h_right fix
  conj_add := h_star_add
  conj_mul := h_star_mul
  conj_conj := h_star_star
  one_ne_zero := one_live
  dec := split
  normal := fun b => (h_len_right b).trans (h_len_left b).symm
  normalize := h_normalize fix
  roots := h_roots fix signed

/-- The countable square-root tower supplies the actual ground field.
No root function or choice of a root is assumed. -/
instance tower : Skew (H Line) := division stable total

theorem order_matters :
    ∃ i j : H Line, Skew.mul i j ≠ Skew.mul j i :=
  h_skew stable

theorem carrier :
    ∃ (F : Type) (s : Skew F), ∃ i j : F, s.mul i j ≠ s.mul j i :=
  ⟨H Line,tower,order_matters⟩

#print axioms division
#print axioms tower
#print axioms order_matters
#print axioms carrier
end Concise.Hamilton
