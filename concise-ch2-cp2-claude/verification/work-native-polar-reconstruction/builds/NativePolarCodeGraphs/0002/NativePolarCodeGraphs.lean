import NativePolarCodes

/-! Clear the two positive integer denominators before comparing
coordinates. The inverse test rejects zero and checks an exact product. -/
set_option genInjectivity false
set_option maxHeartbeats 1900000
namespace Concise.NativeIncidenceDiagram.GaussianCode
open NativeGaussianRational (Scalar)

theorem re_D (c : GaussianCode) : c.value.re*(c.D : Rat)=(c.re : Rat) := by
  change (c.re : Rat)/((c.den : Rat)+1)*(c.D : Rat)=_
  rw [← cast_D]
  exact Rat.div_mul_cancel (Rat.ne_of_gt c.pos_D)

theorem im_D (c : GaussianCode) : c.value.im*(c.D : Rat)=(c.im : Rat) := by
  change (c.im : Rat)/((c.den : Rat)+1)*(c.D : Rat)=_
  rw [← cast_D]
  exact Rat.div_mul_cancel (Rat.ne_of_gt c.pos_D)

private theorem cross {x y : Rat} {r s m n : Int}
    (hm : 0<(m : Rat)) (hn : 0<(n : Rat))
    (hx : x*(m : Rat)=(r : Rat)) (hy : y*(n : Rat)=(s : Rat)) :
    r*n=s*m ↔ x=y := by
  rw [← Rat.intCast_inj,Rat.intCast_mul,Rat.intCast_mul,← hx,← hy]
  constructor
  · intro he
    have hp : (x-y)*((m : Rat)*(n : Rat))=0 := by grind only
    have hz := (Rat.mul_eq_zero.mp hp).resolve_right (Rat.ne_of_gt (Rat.mul_pos hm hn))
    grind only
  · intro he
    grind only

private theorem test_iff (c : GaussianCode) {r s n : Int} {a : Scalar} (hn : 0<(n : Rat))
    (hr : a.re*(n : Rat)=(r : Rat)) (hi : a.im*(n : Rat)=(s : Rat)) :
    c.Test r s n ↔ c.value=a := by
  rw [Test,cross c.pos_D hn c.re_D hr,cross c.pos_D hn c.im_D hi]
  exact ⟨fun h => Scalar.ext h.1 h.2,fun h => ⟨congrArg Scalar.re h,congrArg Scalar.im h⟩⟩

theorem same_iff (c d : GaussianCode) : c.Same d ↔ c.value=d.value :=
  test_iff c d.pos_D d.re_D d.im_D

theorem zero_iff (c : GaussianCode) : c.Zero ↔ c.value=0 := by
  apply test_iff c
  · decide
  · exact Rat.mul_one _
  · exact Rat.mul_one _

theorem one_iff (c : GaussianCode) : c.One ↔ c.value=1 := by
  apply test_iff c
  · decide
  · exact Rat.mul_one _
  · exact Rat.mul_one _

theorem imag_iff (c : GaussianCode) : c.Imag ↔ c.value=NativeGaussianRational.imag := by
  apply test_iff c
  · decide
  · exact Rat.mul_one _
  · exact Rat.mul_one _

theorem neg_iff (c z : GaussianCode) : c.Neg z ↔ z.value= -c.value := by
  apply test_iff z c.pos_D
  · change -c.value.re*(c.D : Rat)=_
    rw [Rat.intCast_neg,← c.re_D]
    grind only
  · change -c.value.im*(c.D : Rat)=_
    rw [Rat.intCast_neg,← c.im_D]
    grind only

private theorem product_pos (c d : GaussianCode) : 0<((c.D*d.D : Int) : Rat) := by
  rw [Rat.intCast_mul]
  exact Rat.mul_pos c.pos_D d.pos_D

theorem add_iff (c d z : GaussianCode) : c.Add d z ↔ z.value=c.value+d.value := by
  apply test_iff z (product_pos c d)
  · change (c.value.re+d.value.re)*_=_
    simp only [Rat.intCast_add,Rat.intCast_mul,← c.re_D,← d.re_D]
    grind only
  · change (c.value.im+d.value.im)*_=_
    simp only [Rat.intCast_add,Rat.intCast_mul,← c.im_D,← d.im_D]
    grind only

theorem mul_iff (c d z : GaussianCode) : c.Mul d z ↔ z.value=c.value*d.value := by
  apply test_iff z (product_pos c d)
  · change (c.value.re*d.value.re-c.value.im*d.value.im)*_=_
    simp only [Rat.intCast_sub,Rat.intCast_mul,← c.re_D,← d.re_D,← c.im_D,← d.im_D]
    grind only
  · change (c.value.re*d.value.im+c.value.im*d.value.re)*_=_
    simp only [Rat.intCast_add,Rat.intCast_mul,← c.re_D,← d.re_D,← c.im_D,← d.im_D]
    grind only

theorem inv_iff (c z : GaussianCode) : c.Inv z ↔ c.value≠0 ∧ z.value=c.value⁻¹ := by
  have h : (⟨1,0,0⟩ : GaussianCode).value=1 :=
    (one_iff _).mp ⟨rfl,rfl⟩
  rw [Inv,zero_iff,mul_iff,h]
  exact ⟨fun he => ⟨he.1,NativeGaussianRational.inverse_unique he.2.symm⟩,
    fun he => ⟨he.1,by rw [he.2]; exact (NativeGaussianRational.mul_inv_cancel he.1).symm⟩⟩

#print axioms same_iff
#print axioms add_iff
#print axioms mul_iff
#print axioms inv_iff
end Concise.NativeIncidenceDiagram.GaussianCode
