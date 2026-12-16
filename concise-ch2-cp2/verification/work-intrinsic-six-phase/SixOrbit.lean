import SixRigid
import SixUniform
import SixSelection

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.ClaudeModel.SixPhase
open Fld RingFast
variable {F : Type} [Fld F] {z r s : F}

theorem square_cases {x a : F} (eq : x*x = a*a) : x=a ∨ x = -a := by
  rcases Fld.dec x a with v|v
  · exact .inl v
  right
  have ne : x + -a ≠ 𝟘 := fun h => v (neg_inj (neg_unique h).symm)
  apply mul_cancel ne
  calc
    _ = x*x + -(a*a) + (x + -a)*(-a) := by xring
    _ = _ := by rw [eq,addN,zero_add]

theorem fourth_cases {i : F} (sq : i*i = -𝟙) (a x : F) :
    (x*x)*(x*x) = (a*a)*(a*a) ↔ x = a ∨ x = i*a ∨ x = -a ∨ x = -(i*a) := by
  have pair : i*a*(i*a) = -(a*a) := by rw [show i*a*(i*a) = i*i*(a*a) by xring,sq,neg_mul,one_mul]
  constructor
  · intro q
    rcases square_cases q with l|r
    · rcases square_cases l with same|opp
      · exact .inl same
      exact .inr (.inr (.inl opp))
    rcases square_cases (r.trans pair.symm) with same|opp
    · exact .inr (.inl same)
    exact .inr (.inr (.inr opp))
  rintro (rfl|rfl|rfl|rfl)
  · rfl
  · rw [pair,neg_mul,mul_neg,neg_neg]
  · xring
  · rw [show -(i*a)*(-(i*a)) = i*a*(i*a) by xring,pair,neg_mul,mul_neg,neg_neg]

theorem cyclic_step {i : F} (sq : i*i = -𝟙) (a : F) :
    i*(i*a) = -a ∧ i*(-a) = -(i*a) ∧ i*(-(i*a)) = a := by
  have p : i*(i*a) = -a := by rw [← mulA,sq,neg_mul,one_mul]
  exact ⟨p,mul_neg _ _,by rw [mul_neg,p,neg_neg]⟩

/-- Exactness determines the support up to an overall phase, without
    prescribing the ordering or distinctness of the four directions. -/
theorem minimal_orbit (a b c d p q r s : F)
    (ua : a*a† = 𝟙) (ub : b*b† = 𝟙) (uc : c*c† = 𝟙) (ud : d*d† = 𝟙)
    (pa : p† = p) (qb : q† = q) (rc : r† = r) (sd : s† = s)
    (h : Angular (rule a b c d p q r s)) :
    (p = 𝟙 ∧ q = 𝟙 ∧ r = 𝟙 ∧ s = 𝟙) ∧
    ∃ i : F, i*i = -𝟙 ∧ i† = -i ∧ CycleForms.Compatible (sm i) ∧
      (∀ x, (x=a ∨ x=b ∨ x=c ∨ x=d) ↔ x=a ∨ x=i*a ∨ x= -a ∨ x= -(i*a)) ∧
      i*(i*a) = -a ∧ i*(-a) = -(i*a) ∧ i*(-(i*a)) = a := by
  obtain ⟨m,u,v,w⟩ := extract a b c d p q r s h
  obtain ⟨i,sq⟩ := four_root a b c d p q r s ua ub uc ud pa qb rc sd m u v w
  have sk := CycleForms.forced_skew sq
  have support := support_fourth a b c d p q r s ua ub uc ud pa qb rc sd h
  exact ⟨uniform_weights a b c d p q r s ua ub uc ud pa qb rc sd h,
    i,sq,sk,(CycleForms.exact_iff _).mpr ⟨i,sq,sk,fun _ => rfl⟩,
    fun x => (support x).trans (fourth_cases sq a x),cyclic_step sq a⟩

#print axioms square_cases
#print axioms fourth_cases
#print axioms cyclic_step
#print axioms minimal_orbit
end Concise.ClaudeModel.SixPhase
