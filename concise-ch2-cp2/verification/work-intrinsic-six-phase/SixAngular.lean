import SixLower

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.ClaudeModel.SixPhase
open Fld RingFast
variable {F : Type} [Fld F] {z r s : F}

/-- Exact integration of the one angular variable in a cubic product.
    The mass four is the convention used by the compact design. -/
def Angular (L : (F → F) → F) :=
  ∀ A B u v : F, L (fun e => cu (A + e† * u) * cu (B + e * v)) =
    four * (cu A * cu B + (nine * (A * A * (B * B) * (u * v)) +
      (nine * (A * B * (u * u * (v * v))) + cu u * cu v)))

def rule (a b c d p q r s : F) (g : F → F) :=
  p*g a + q*g b + r*g c + s*g d

theorem extract (a b c d p q r s : F) (h : Angular (rule a b c d p q r s)) :
    p+q+r+s = four ∧ p*a+q*b+r*c+s*d = 𝟘 ∧
      p*(a*a)+q*(b*b)+r*(c*c)+s*(d*d) = 𝟘 ∧
      p*cu a+q*cu b+r*cu c+s*cu d = 𝟘 := by
  have test (x y : F) :
      rule a b c d p q r s (fun e => cu (x + e*y)) = four*cu x := by
    refine Eq.trans ?_ ((h 𝟙 x 𝟘 y).trans ?_)
    · unfold rule
      dsimp only
      rw [mul_zero,mul_zero,mul_zero,mul_zero,add0]
      have one : cu (𝟙 : F) = 𝟙 := by xring [cu]
      rw [one,one_mul,one_mul,one_mul,one_mul]
    xring [cu]
  have ma := test 𝟙 𝟘
  have mc := test 𝟘 𝟙
  have l := test 𝟙 𝟙
  have m := test 𝟙 (-𝟙)
  unfold rule at ma mc l m
  dsimp only at ma mc l m
  have one : cu (𝟙 : F) = 𝟙 := by xring [cu]
  have zero : cu (𝟘 : F) = 𝟘 := by xring [cu]
  rw [mul_zero,mul_zero,mul_zero,mul_zero,add0,one,mul1,mul1,mul1,mul1,mul1] at ma
  rw [mul1,mul1,mul1,mul1,zero_add,zero_add,zero_add,zero_add,zero,mul_zero] at mc
  refine ⟨ma,?_,?_,mc⟩
  · apply mul_cancel six_ne
    calc
      _ = (p*cu (𝟙+a*𝟙)+q*cu (𝟙+b*𝟙)+r*cu (𝟙+c*𝟙)+s*cu (𝟙+d*𝟙)) +
          -(p*cu (𝟙+a*(-𝟙))+q*cu (𝟙+b*(-𝟙))+r*cu (𝟙+c*(-𝟙))+s*cu (𝟙+d*(-𝟙))) +
          -(two*(p*cu a+q*cu b+r*cu c+s*cu d)) := by xring [cu,six,two,three]
      _ = _ := by rw [l,m,mc]; xring
  · apply mul_cancel six_ne
    calc
      _ = (p*cu (𝟙+a*𝟙)+q*cu (𝟙+b*𝟙)+r*cu (𝟙+c*𝟙)+s*cu (𝟙+d*𝟙)) +
          (p*cu (𝟙+a*(-𝟙))+q*cu (𝟙+b*(-𝟙))+r*cu (𝟙+c*(-𝟙))+s*cu (𝟙+d*(-𝟙))) +
          -(two*(p+q+r+s)) := by xring [cu,six,two,three]
      _ = _ := by rw [l,m,ma,one]; xring [two]

theorem too_short (a b c p q r : F) (ua : a*a† = 𝟙) (ub : b*b† = 𝟙) (uc : c*c† = 𝟙) :
    ¬ Angular (rule a b c 𝟙 p q r 𝟘) := by
  intro h
  obtain ⟨m,u,v,w⟩ := extract _ _ _ _ _ _ _ _ h
  rw [add0] at m
  rw [zero_mul,add0] at u v w
  exact three_impossible a b c p q r ua ub uc m u v w

/-- A candidate minimal rule need not be given as a group orbit. -/
def FourRule (F : Type) [Fld F] :=
  ∃ a b c d p q r s : F, a*a† = 𝟙 ∧ b*b† = 𝟙 ∧ c*c† = 𝟙 ∧ d*d† = 𝟙 ∧
    p† = p ∧ q† = q ∧ r† = r ∧ s† = s ∧ Angular (rule a b c d p q r s)

theorem four_of_phase {i : F} (sq : i*i = -𝟙) : FourRule F := by
  have sk := CycleForms.forced_skew sq
  have u : i*i† = 𝟙 := by rw [sk,mul_neg,sq,neg_neg]
  have n : -i*(-i)† = 𝟙 := by rw [cjN,neg_mul,mul_neg,neg_neg,u]
  refine ⟨𝟙,-𝟙,i,-i,𝟙,𝟙,𝟙,𝟙,by xring,by xring,u,n,cj1,cj1,cj1,cj1,?_⟩
  intro A B v w
  unfold rule
  dsimp only
  rw [one_mul (cu _ * cu _),one_mul (cu _ * cu _),one_mul (cu _ * cu _),one_mul (cu _ * cu _),cj1,cneg,cjN,addA,addA]
  exact ClaudeModel.ph3 sq sk A B v w

#print axioms Angular
#print axioms rule
#print axioms extract
#print axioms too_short
#print axioms FourRule
#print axioms four_of_phase
end Concise.ClaudeModel.SixPhase
