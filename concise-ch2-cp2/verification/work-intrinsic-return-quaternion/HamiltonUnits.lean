import HamiltonDivision

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
namespace Concise.Hamilton
open Concise.ClaudeModel Concise.ClaudeModel.Fld


variable {F : Type} [Fld F]

def hi (F : Type) [Fld F] : H F := ⟨𝟘,𝟙,𝟘,𝟘⟩
def hj (F : Type) [Fld F] : H F := ⟨𝟘,𝟘,𝟙,𝟘⟩

theorem hi_sign : star (hi F) = neg (hi F) := by
  apply hext <;> dsimp only [hi,star,neg] <;> fring

theorem hi_square : mul (hi F) (hi F) = neg (real 𝟙) := by
  apply hext <;> dsimp only [hi,mul,neg,real] <;> fring

theorem hi_unit : mul (hi F) (star (hi F)) = real 𝟙 := by
  apply hext <;> dsimp only [hi,mul,star,real] <;> fring

theorem hj_sign : star (hj F) = neg (hj F) := by
  apply hext <;> dsimp only [hj,star,neg] <;> fring

theorem hj_square : mul (hj F) (hj F) = neg (real 𝟙) := by
  apply hext <;> dsimp only [hj,mul,neg,real] <;> fring

theorem hj_unit : mul (hj F) (star (hj F)) = real 𝟙 := by
  apply hext <;> dsimp only [hj,mul,star,real] <;> fring

theorem sign (fix : ∀ a : F, a†=a) : real (𝟙 : F) ≠ neg (real 𝟙) :=
  fun eq => Cplx.real_no_i fix 𝟙 ((mul1 _).trans (congrArg H.a eq))

theorem hi_hj (fix : ∀ a : F, a†=a) :
    mul (hi F) (hj F) ≠ mul (hj F) (hi F) := by
  have ij : (mul (hi F) (hj F)).d = 𝟙 := by dsimp only [hi,hj,mul]; fring
  have ji : (mul (hj F) (hi F)).d = -𝟙 := by dsimp only [hi,hj,mul]; fring
  exact fun h => Cplx.real_no_i fix 𝟙 ((mul1 _).trans
    (ij.symm.trans ((congrArg H.d h).trans ji)))

#print axioms hi
#print axioms hj
#print axioms hi_sign
#print axioms hi_square
#print axioms hi_unit
#print axioms hj_sign
#print axioms hj_square
#print axioms hj_unit
#print axioms sign
#print axioms hi_hj
end Concise.Hamilton
