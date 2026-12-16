import SixAngular
import SixFour

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.ClaudeModel.SixPhase
open Fld RingFast
variable {F : Type} [Fld F] {a b c d p q r s : F}

theorem uniform_transfer {L M : (F → F) → F} (h : Angular L) (eq : ∀ f, M f = L f) :
    Angular M := fun _ _ _ _ => (eq _).trans (h _ _ _ _)

theorem uniform_rotate (h : Angular (rule a b c d p q r s)) :
    Angular (rule b c d a q r s p) := by
  apply uniform_transfer h
  intro f
  xring [rule]

/-- Merging any repeated first node would yield a three-node rule. -/
theorem uniform_distinct (ua : a*a† = 𝟙) (ub : b*b† = 𝟙) (uc : c*c† = 𝟙) (ud : d*d† = 𝟙)
    (h : Angular (rule a b c d p q r s)) : b ≠ a ∧ c ≠ a ∧ d ≠ a := by
  refine ⟨?_,?_,?_⟩
  · intro eq
    subst b
    apply too_short a c d (p+q) r s ua uc ud
    apply uniform_transfer h
    intro f
    xring [rule]
  · intro eq
    subst c
    apply too_short a b d (p+r) q s ua ub ud
    apply uniform_transfer h
    intro f
    xring [rule]
  intro eq
  subst d
  apply too_short a b c (p+s) q r ua ub uc
  apply uniform_transfer h
  intro f
  xring [rule]

/-- The quotient of z⁴−a⁴ by z−a vanishes at every other node. -/
theorem uniform_zero {z : F} (ne : z ≠ a) (pow : (z*z)*(z*z) = (a*a)*(a*a)) :
    cu a + (a*a)*z + a*(z*z) + cu z = 𝟘 := by
  have nz : z + -a ≠ 𝟘 := fun h => ne (neg_inj (neg_unique h).symm)
  apply mul_cancel nz
  refine Eq.trans (b:=(z*z)*(z*z) + -((a*a)*(a*a))) ?_ ?_
  · xring [cu]
  rw [pow,addN,mul_zero]

/-- Testing this quotient against the first three moments isolates
    the first weight. The sole normalization is the total mass four. -/
theorem uniform_first (ua : a*a† = 𝟙) (ub : b*b† = 𝟙) (uc : c*c† = 𝟙) (ud : d*d† = 𝟙)
    (pa : p† = p) (qb : q† = q) (rc : r† = r) (sd : s† = s)
    (h : Angular (rule a b c d p q r s)) : p = 𝟙 := by
  obtain ⟨mass,m1,m2,m3⟩ := extract _ _ _ _ _ _ _ _ h
  obtain ⟨ba,ca,da⟩ := uniform_distinct ua ub uc ud h
  have pow := common_fourth a b c d p q r s ua ub uc ud pa qb rc sd mass m1 m2 m3
  have zb := uniform_zero ba (pow b (.inr (.inl rfl)))
  have zc := uniform_zero ca (pow c (.inr (.inr (.inl rfl))))
  have zd := uniform_zero da (pow d (.inr (.inr (.inr rfl))))
  have na : a ≠ 𝟘 := by
    intro eq
    rw [eq,zero_mul] at ua
    exact Fld.one_ne_zero ua.symm
  have live : four*cu a ≠ 𝟘 := mul_ne (mul_ne two_ne two_ne) (mul_ne (mul_ne na na) na)
  have balance :
      four*cu a*p + q*(cu a+(a*a)*b+a*(b*b)+cu b) +
        r*(cu a+(a*a)*c+a*(c*c)+cu c) + s*(cu a+(a*a)*d+a*(d*d)+cu d) =
      (p+q+r+s)*cu a + (a*a)*(p*a+q*b+r*c+s*d) +
        a*(p*(a*a)+q*(b*b)+r*(c*c)+s*(d*d)) + (p*cu a+q*cu b+r*cu c+s*cu d) := by
    xring [cu,four,two]
  rw [zb,zc,zd,mass,m1,m2,m3] at balance
  apply mul_cancel live
  exact Eq.trans (by xring) (balance.trans (by xring))

theorem uniform_weights (a b c d p q r s : F)
    (ua : a*a† = 𝟙) (ub : b*b† = 𝟙) (uc : c*c† = 𝟙) (ud : d*d† = 𝟙)
    (pa : p† = p) (qb : q† = q) (rc : r† = r) (sd : s† = s)
    (h : Angular (rule a b c d p q r s)) : p=𝟙 ∧ q=𝟙 ∧ r=𝟙 ∧ s=𝟙 := by
  have hq := uniform_rotate h
  have hr := uniform_rotate hq
  exact ⟨uniform_first ua ub uc ud pa qb rc sd h,
    uniform_first ub uc ud ua qb rc sd pa hq,
    uniform_first uc ud ua ub rc sd pa qb hr,
    uniform_first ud ua ub uc sd pa qb rc (uniform_rotate hr)⟩

#print axioms uniform_transfer
#print axioms uniform_rotate
#print axioms uniform_distinct
#print axioms uniform_zero
#print axioms uniform_first
#print axioms uniform_weights
end Concise.ClaudeModel.SixPhase
