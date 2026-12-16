import CycleModel

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.ClaudeModel.SixPhase
open Fld RingFast
variable {F : Type} [Fld F]

/-- The weighted sum of (X-a)(X-b)(X-c) over its three roots is zero.
    Vanishing moments of degrees one to three leave just the nonzero
    constant times the total mass. Zero weights and repeated nodes are
    allowed, so the obstruction also covers shorter rules. -/
theorem three_impossible (a b c p q r : F) (ua : a*a† = 𝟙) (ub : b*b† = 𝟙) (uc : c*c† = 𝟙)
    (mass : p+q+r = four) (m1 : p*a+q*b+r*c = 𝟘)
    (m2 : p*(a*a)+q*(b*b)+r*(c*c) = 𝟘) (m3 : p*cu a+q*cu b+r*cu c = 𝟘) : False := by
  have nz (x : F) (unit : x*x† = 𝟙) : x ≠ 𝟘 := by
    intro eq
    rw [eq,zero_mul] at unit
    exact Fld.one_ne_zero unit.symm
  have nonzero : four * (a*b*c) ≠ 𝟘 :=
    mul_ne (mul_ne two_ne two_ne) (mul_ne (mul_ne (nz a ua) (nz b ub)) (nz c uc))
  have ident : (p+q+r) * (a*b*c) =
      (p*cu a+q*cu b+r*cu c) + -((a+b+c) * (p*(a*a)+q*(b*b)+r*(c*c))) +
      (a*b+b*c+c*a) * (p*a+q*b+r*c) := by
    xring [cu]
  rw [mass,m1,m2,m3] at ident
  exact nonzero (ident.trans (by xring))

#print axioms three_impossible
end Concise.ClaudeModel.SixPhase
