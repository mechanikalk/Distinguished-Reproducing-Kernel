import HamiltonSelect

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
namespace Concise.Hamilton
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F]

theorem root_identity (x : H F) {r : F} (h : r*r = length2 x) :
    mul (add x (real r)) (add x (real r)) =
      mul (real ((x.a+r)+(x.a+r))) x := by
  apply hext
  · dsimp only [mul,add,real]
    calc
      _ = ((x.a+r)+(x.a+r))*x.a + (r*r + -length2 x) := by fring [length2]
      _ = _ := by rw [h,addN,add0]; fring
  · dsimp only [mul,add,real]; fring
  · dsimp only [mul,add,real]; fring
  · dsimp only [mul,add,real]; fring

theorem scaled_root {x y : H F} {q d : F}
    (s : mul y y = mul (real d) x) (h : q*q*d = 𝟙) :
    mul (mul (real q) y) (mul (real q) y) = x := by
  calc
    _ = mul (mul (real q) (real q)) (mul y y) := by
      rw [h_mul_assoc,← h_mul_assoc y,← h_central q y,h_mul_assoc (real q) y y,
        ← h_mul_assoc]
    _ = x := by rw [s,← h_mul_assoc,h_real_mul,h_real_mul,h,h_one_mul]

theorem root_real (signed : ∀ a : F, (∃ p, p*p = a) ∨ (∃ p, p*p = -a)) (a : F) :
    ∃ y, mul y y = real a := by
  rcases signed a with ⟨p,h⟩|⟨p,h⟩
  · exact ⟨real p,(h_real_mul p p).trans (congrArg real h)⟩
  refine ⟨⟨𝟘,p,𝟘,𝟘⟩,?_⟩
  apply hext
  · dsimp only [mul,real]
    rw [h]
    fring
  · dsimp only [mul,real]; fring
  · dsimp only [mul,real]; fring
  · dsimp only [mul,real]; fring

/-- The two signs of the norm root suffice, without a chosen ordering,
trigonometric coordinates or a prior quaternion square-root operation. -/
theorem h_roots (fix : ∀ a : F, a† = a)
    (signed : ∀ a : F, (∃ p, p*p = a) ∨ (∃ p, p*p = -a)) (x : H F) :
    ∃ y, mul y y = x := by
  obtain ⟨t,h,k⟩ := imaginary fix x
  rcases Fld.dec t 𝟘 with z|nz
  · obtain ⟨y,w⟩ := root_real signed x.a
    exact ⟨y,w.trans (k z).symm⟩
  obtain ⟨n,s,_⟩ := norm_square fix x
  obtain ⟨r,q,hr,hq⟩ := choose_norm fix signed nz (s.trans h)
  exact ⟨_,scaled_root (root_identity x (hr.trans s)) hq⟩

#print axioms root_identity
#print axioms scaled_root
#print axioms root_real
#print axioms h_roots
end Concise.Hamilton
