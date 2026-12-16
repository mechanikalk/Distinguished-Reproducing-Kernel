import HamiltonCore

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
namespace Concise.Hamilton
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F]

theorem h_add_assoc (x y z : H F) : add (add x y) z = add x (add y z) := by
  apply hext <;> dsimp only [add] <;> fring

theorem h_add_comm (x y : H F) : add x y = add y x := by
  apply hext <;> dsimp only [add] <;> fring

theorem h_add_zero (x : H F) : add x (real 𝟘) = x := by
  apply hext <;> dsimp only [add,real] <;> fring

theorem h_add_neg (x : H F) : add x (neg x) = real 𝟘 := by
  apply hext <;> dsimp only [add,neg,real] <;> fring

theorem h_one_mul (x : H F) : mul (real 𝟙) x = x := by
  apply hext <;> dsimp only [mul,real] <;> fring

theorem h_mul_one (x : H F) : mul x (real 𝟙) = x := by
  apply hext <;> dsimp only [mul,real] <;> fring

theorem h_mul_add (x y z : H F) : mul x (add y z) = add (mul x y) (mul x z) := by
  apply hext <;> dsimp only [mul,add] <;> fring

theorem h_add_mul (x y z : H F) : mul (add x y) z = add (mul x z) (mul y z) := by
  apply hext <;> dsimp only [mul,add] <;> fring

theorem h_star_add (x y : H F) : star (add x y) = add (star x) (star y) := by
  apply hext <;> dsimp only [star,add] <;> fring

theorem h_star_mul (x y : H F) : star (mul x y) = mul (star y) (star x) := by
  apply hext <;> dsimp only [star,mul] <;> fring

theorem h_star_star (x : H F) : star (star x) = x := by
  apply hext <;> dsimp only [star] <;> fring

theorem h_len_right (x : H F) : mul x (star x) = real (length2 x) := by
  apply hext <;> dsimp only [star,mul,real,length2] <;> fring

theorem h_len_left (x : H F) : mul (star x) x = real (length2 x) := by
  apply hext <;> dsimp only [star,mul,real,length2] <;> fring

theorem h_real_mul (x y : F) : mul (real x) (real y) = real (x*y) := by
  apply hext <;> dsimp only [mul,real] <;> fring

theorem h_real_add (x y : F) : add (real x) (real y) = real (x+y) := by
  apply hext <;> dsimp only [add,real] <;> fring

theorem h_real_star (x : F) : star (real x) = real x := by
  apply hext <;> dsimp only [star,real] <;> fring

theorem h_central (r : F) (x : H F) : mul (real r) x = mul x (real r) := by
  apply hext <;> dsimp only [real,mul] <;> fring

theorem h_mul_assoc (x y z : H F) : mul (mul x y) z = mul x (mul y z) := by
  apply hext <;> dsimp only [mul] <;> fring

#print axioms h_add_assoc
#print axioms h_add_comm
#print axioms h_add_zero
#print axioms h_add_neg
#print axioms h_one_mul
#print axioms h_mul_one
#print axioms h_mul_add
#print axioms h_add_mul
#print axioms h_star_add
#print axioms h_star_mul
#print axioms h_star_star
#print axioms h_len_right
#print axioms h_len_left
#print axioms h_real_mul
#print axioms h_real_add
#print axioms h_real_star
#print axioms h_central
#print axioms h_mul_assoc
end Concise.Hamilton
