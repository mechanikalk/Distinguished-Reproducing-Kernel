import SixFour
import SixAngular

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
namespace Concise.ClaudeModel.SixPhase
open Fld RingFast
variable {F : Type} [Fld F]

/-- The rule includes every fourth root of the common fourth power.
    At a missing root x, the cubic quotient of x⁴ − z⁴ by x − z
    would vanish at all four nodes, yet its average is 4x³. -/
theorem support_fourth (a b c d p q r s : F)
    (ua : a*a† = 𝟙) (ub : b*b† = 𝟙) (uc : c*c† = 𝟙) (ud : d*d† = 𝟙)
    (pa : p† = p) (qb : q† = q) (rc : r† = r) (sd : s† = s)
    (h : Angular (rule a b c d p q r s)) :
    ∀ x : F, (x=a ∨ x=b ∨ x=c ∨ x=d) ↔ (x*x)*(x*x) = (a*a)*(a*a) := by
  obtain ⟨mass,m1,m2,m3⟩ := extract _ _ _ _ _ _ _ _ h
  have pow := common_fourth a b c d p q r s ua ub uc ud pa qb rc sd mass m1 m2 m3
  intro x
  refine ⟨pow x,?_⟩
  intro eq
  rcases Fld.dec x a with xa|na
  · exact .inl xa
  rcases Fld.dec x b with xb|nb
  · exact .inr (.inl xb)
  rcases Fld.dec x c with xc|nc
  · exact .inr (.inr (.inl xc))
  rcases Fld.dec x d with xd|nd
  · exact .inr (.inr (.inr xd))
  have nx : x ≠ 𝟘 := by
    intro zero
    have live : a ≠ 𝟘 := by
      intro z
      rw [z,zero_mul] at ua
      exact Fld.one_ne_zero ua.symm
    have aa := mul_ne live live
    apply mul_ne aa aa
    rw [←eq,zero,zero_mul,zero_mul]
  have vanish (z : F) (ne : x ≠ z) (node : z=a ∨ z=b ∨ z=c ∨ z=d) :
      cu x + (x*x)*z + x*(z*z) + cu z = 𝟘 := by
    have nz : x + -z ≠ 𝟘 := fun hv => ne (neg_inj (neg_unique hv).symm)
    apply mul_cancel nz
    refine Eq.trans (b:=(x*x)*(x*x) + -((z*z)*(z*z))) ?_ ?_
    · xring [cu]
    rw [eq,pow z node,addN,mul_zero]
  have za := vanish a na (.inl rfl)
  have zb := vanish b nb (.inr (.inl rfl))
  have zc := vanish c nc (.inr (.inr (.inl rfl)))
  have zd := vanish d nd (.inr (.inr (.inr rfl)))
  have bad : four*cu x = 𝟘 := by
    calc
      _ = (p+q+r+s)*cu x + (x*x)*(p*a+q*b+r*c+s*d) +
          x*(p*(a*a)+q*(b*b)+r*(c*c)+s*(d*d)) + (p*cu a+q*cu b+r*cu c+s*cu d) := by
        rw [mass,m1,m2,m3]
        xring
      _ = p*(cu x+(x*x)*a+x*(a*a)+cu a) + q*(cu x+(x*x)*b+x*(b*b)+cu b) +
          r*(cu x+(x*x)*c+x*(c*c)+cu c) + s*(cu x+(x*x)*d+x*(d*d)+cu d) := by xring
      _ = _ := by rw [za,zb,zc,zd]; xring
  exact (mul_ne (mul_ne two_ne two_ne) (mul_ne (mul_ne nx nx) nx) bad).elim

#print axioms support_fourth

end Concise.ClaudeModel.SixPhase
