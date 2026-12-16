import HamiltonLaws

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
namespace Concise.Hamilton
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F]
variable (fix : ∀ a : F, a† = a)

include fix in
theorem sum_pair (x y : F) : ∃ t : F, t*t = x*x + y*y := by
  obtain ⟨t,r⟩ := Fld.pyth x y
  rw [fix,fix,fix] at r
  exact ⟨t,r⟩

include fix in
theorem norm_square (x : H F) :
    ∃ t : F, t*t = length2 x ∧ (t = 𝟘 → x = real 𝟘) := by
  obtain ⟨u,hu⟩ := sum_pair fix x.a x.b
  obtain ⟨v,hv⟩ := sum_pair fix x.c x.d
  obtain ⟨t,ht⟩ := sum_pair fix u v
  refine ⟨t,by unfold length2; rw [ht,hu,hv],?_⟩
  intro z
  have uv := Cplx.sum_zero fix u v (ht.symm.trans (by rw [z,mul_zero]))
  obtain ⟨a,b⟩ := Cplx.sum_zero fix x.a x.b (hu.symm.trans (by rw [uv.1,mul_zero]))
  obtain ⟨c,d⟩ := Cplx.sum_zero fix x.c x.d (hv.symm.trans (by rw [uv.2,mul_zero]))
  exact hext a b c d

include fix in
theorem norm_live (x : H F) (nz : x ≠ real 𝟘) : length2 x ≠ 𝟘 := by
  intro z
  obtain ⟨t,ht,k⟩ := norm_square fix x
  apply nz
  apply k
  exact (Cplx.sum_zero fix t t (by rw [ht,z,add0])).1

include fix in
theorem h_right (x : H F) (nz : x ≠ real 𝟘) : mul x (reciprocal x) = real 𝟙 := by
  unfold reciprocal
  rw [← h_mul_assoc,h_len_right,h_real_mul,mulI (norm_live fix x nz)]

include fix in
theorem h_left (x : H F) (nz : x ≠ real 𝟘) : mul (reciprocal x) x = real 𝟙 := by
  unfold reciprocal
  rw [h_mul_assoc,h_central,← h_mul_assoc,h_len_left,h_real_mul,mulI (norm_live fix x nz)]

theorem inverse_square {t u : F} (h : t*t = u) (nz : t ≠ 𝟘) :
    (Fld.inv t * Fld.inv t) * u = 𝟙 := by
  calc
    _ = (t * Fld.inv t)*(t * Fld.inv t) := by rw [← h]; fring
    _ = _ := by rw [mulI nz,mul1]

include fix in
theorem h_normalize (x : H F) :
    ∃ q, star q = q ∧ (∀ y, mul q y = mul y q) ∧
      mul (mul q q) (add (real 𝟙) (mul x (star x))) = real 𝟙 := by
  obtain ⟨u,hu,_⟩ := norm_square fix x
  obtain ⟨t,ht⟩ := sum_pair fix 𝟙 u
  have nz : t ≠ 𝟘 := by
    intro z
    exact Fld.one_ne_zero (Cplx.sum_zero fix 𝟙 u (ht.symm.trans (by rw [z,mul_zero]))).1
  rw [mul1,hu] at ht
  refine ⟨real (Fld.inv t),h_real_star _,h_central _,?_⟩
  rw [h_len_right,h_real_add,h_real_mul,h_real_mul,inverse_square ht nz]

include fix in
theorem h_skew : ∃ x y : H F, mul x y ≠ mul y x := by
  let i : H F := ⟨𝟘,𝟙,𝟘,𝟘⟩
  let j : H F := ⟨𝟘,𝟘,𝟙,𝟘⟩
  have ij : (mul i j).d = 𝟙 := by dsimp only [i,j,mul]; fring
  have ji : (mul j i).d = -𝟙 := by dsimp only [i,j,mul]; fring
  exact ⟨i,j,fun h => Cplx.real_no_i fix 𝟙 ((mul1 _).trans
    (ij.symm.trans ((congrArg H.d h).trans ji)))⟩

#print axioms sum_pair
#print axioms norm_square
#print axioms norm_live
#print axioms h_right
#print axioms h_left
#print axioms inverse_square
#print axioms h_normalize
#print axioms h_skew
end Concise.Hamilton
