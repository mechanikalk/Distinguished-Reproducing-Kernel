import HamiltonNorm

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
namespace Concise.Hamilton
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F]

/-- The sum of the squares of the three imaginary coordinates has a
square root and can vanish only on the ground line. -/
theorem imaginary (fix : ∀ a : F, a† = a) (x : H F) :
    ∃ t : F, length2 x = x.a*x.a + t*t ∧ (t=𝟘 → x = real x.a) := by
  obtain ⟨u,h⟩ := sum_pair fix x.c x.d
  obtain ⟨t,s⟩ := sum_pair fix x.b u
  refine ⟨t,?_,?_⟩
  · unfold length2
    rw [s,h,addA]
  intro z
  obtain ⟨bb,uu⟩ := Cplx.sum_zero fix x.b u (s.symm.trans (by rw [z,mul_zero]))
  obtain ⟨cc,dd⟩ := Cplx.sum_zero fix x.c x.d (h.symm.trans (by rw [uu,mul_zero]))
  exact hext rfl bb cc dd

theorem twice_live (fix : ∀ a : F, a† = a) {t : F} (nz : t ≠ 𝟘) :
    t + t ≠ 𝟘 := by
  intro eq
  exact nz (Cplx.sum_zero fix t t (by rw [← mulD,eq,mul_zero])).1

/-- If the first factor is a negative square, the product identity
supplies the required normalization on the other factor. -/
theorem normalize_factor (signed : ∀ a : F, (∃ p, p*p = a) ∨ (∃ p, p*p = -a))
    {a b t : F} (nz : t ≠ 𝟘) (factor : -(a*b) = t*t) :
    (∃ q, q*q*a = 𝟙) ∨ (∃ q, q*q*b = 𝟙) := by
  rcases signed a with ⟨p,h⟩ | ⟨p,h⟩
  · have live : p ≠ 𝟘 := by
      intro z
      have eq : t*t = 𝟘 := factor.symm.trans (by rw [← h,z,mul_zero,zero_mul,neg_zero])
      have nt := congrArg (fun v : F => v * Fld.inv t) eq
      change t*t*Fld.inv t = 𝟘 * Fld.inv t at nt
      rw [mulA,mulI nz,mul1,zero_mul] at nt
      exact nz nt
    exact .inl ⟨_,inverse_square h live⟩
  right
  refine ⟨p * Fld.inv t,?_⟩
  calc
    _ = (Fld.inv t * Fld.inv t) * (p*p*b) := by fring
    _ = (Fld.inv t * Fld.inv t) * (t*t) := by rw [h,neg_mul,factor]
    _ = 𝟙 := inverse_square rfl nz

/-- Change the sign of the norm root if necessary. -/
theorem choose_norm (fix : ∀ a : F, a† = a)
    (signed : ∀ a : F, (∃ p, p*p = a) ∨ (∃ p, p*p = -a))
    {a t n : F} (nz : t ≠ 𝟘) (h : n*n = a*a + t*t) :
    ∃ r q, r*r = n*n ∧ q*q*((a+r)+(a+r)) = 𝟙 := by
  have prod : -(((a+n)+(a+n))*((a+ -n)+(a+ -n))) = (t+t)*(t+t) := by
    calc
      _ = ((n*n + -(a*a)) + (n*n + -(a*a))) + ((n*n + -(a*a)) + (n*n + -(a*a))) := by fring
      _ = _ := by rw [h]; fring
  rcases normalize_factor signed (twice_live fix nz) prod with ⟨q,s⟩|⟨q,s⟩
  · exact ⟨n,q,rfl,s⟩
  exact ⟨-n,q,by fring,s⟩

#print axioms imaginary
#print axioms twice_live
#print axioms normalize_factor
#print axioms choose_norm
end Concise.Hamilton
