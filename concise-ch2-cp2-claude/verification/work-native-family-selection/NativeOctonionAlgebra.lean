import NativeOctonionProbes

/-! The real carrier is closed under the literal product and the compact
kernel. Composition of squared norms tests the full Fano table for arbitrary
input pairs, independently of the scalar probes. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 4000000
namespace Concise.NativeOctonion
open NativeCompletedScalarAlgebra
open NativeCompletedQuadrance (star_sub)

theorem star_seven (a b c d e f g : Scalar) (i : Fin 7) :
    star (seven a b c d e f g i)=seven (star a) (star b) (star c) (star d) (star e) (star f) (star g) i := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem gram_real {u v : Vertical} (hu : ∀ i, star (u i)=u i) (hv : ∀ i, star (v i)=v i) :
    star (gram u v)=gram u v := by
  simp only [gram,star_add,star_mul,hu,hv]

theorem cross_real {u v : Vertical} (hu : ∀ i, star (u i)=u i) (hv : ∀ i, star (v i)=v i)
    (i : Fin 7) : star (cross u v i)=cross u v i := by
  simp only [cross,star_seven,star_add,star_sub,star_mul,hu,hv]

theorem mul_real {x y : Horizontal} (hx : IsReal x) (hy : IsReal y) : IsReal (octMul x y) := by
  constructor
  · simp only [octMul,star_sub,star_mul,hx.1,hy.1,gram_real hx.2 hy.2]
  · intro i
    simp only [octMul,star_add,star_mul,hx.1,hx.2,hy.1,hy.2,cross_real hx.2 hy.2]

theorem conj_real {x : Horizontal} (hx : IsReal x) : IsReal (octConj x) := by
  refine ⟨hx.1,fun i => ?_⟩
  simp only [octConj,star_neg,hx.2]

theorem normSq_real {x : Horizontal} (hx : IsReal x) : star (normSq x)=normSq x := by
  rw [normSq,show x.1^2=x.1*x.1 by grind only,star_add,star_mul,hx.1,gram_real hx.2 hx.2]

theorem weight_real {x : Horizontal} (hx : IsReal x) : IsReal (weight x) := by
  constructor
  · simp only [weight,scale,star_mul,normSq_real hx,hx.1]
  · intro i
    simp only [weight,scale,star_mul,normSq_real hx,hx.2]

theorem shift_real {x : Horizontal} (hx : IsReal x) : IsReal (shift x) := by
  refine ⟨?_,hx.2⟩
  simp only [shift,star_add,star_one,hx.1]

theorem kernel_real {x y : Horizontal} (hx : IsReal x) (hy : IsReal y) : IsReal (kernel x y) :=
  weight_real (shift_real (mul_real hx (conj_real hy)))

theorem gram_seven (a b c d e f g : Scalar) (v : Vertical) :
    gram (seven a b c d e f g) v=a*v 0+b*v 1+c*v 2+d*v 3+e*v 4+f*v 5+g*v 6 := rfl

theorem gram_seven_self (a b c d e f g : Scalar) :
    gram (seven a b c d e f g) (seven a b c d e f g)=a*a+b*b+c*c+d*d+e*e+f*f+g*g := rfl

theorem cross_orthogonal (u v : Vertical) :
    gram (cross u v) u=0 ∧ gram (cross u v) v=0 := by
  simp only [cross,gram_seven]
  constructor <;> grind only

theorem cross_norm (u v : Vertical) :
    gram (cross u v) (cross u v)=gram u u * gram v v - gram u v ^ 2 := by
  rw [cross,gram_seven_self]
  simp only [gram]
  grind only

theorem gram_combination (a b : Scalar) (u v w : Vertical) :
    let p := fun i => a*v i+b*u i+w i
    gram p p=a^2*gram v v+b^2*gram u u+gram w w+2*a*b*gram u v+
      2*a*gram w v+2*b*gram w u := by
  simp only [gram]
  grind only

theorem normSq_mul (x y : Horizontal) :
    normSq (octMul x y)=normSq x*normSq y := by
  have h := gram_combination x.1 y.1 x.2 y.2 (cross x.2 y.2)
  dsimp only at h
  rw [(cross_orthogonal x.2 y.2).1,(cross_orthogonal x.2 y.2).2,cross_norm] at h
  simp only [normSq,octMul,h]
  grind only

end Concise.NativeOctonion
