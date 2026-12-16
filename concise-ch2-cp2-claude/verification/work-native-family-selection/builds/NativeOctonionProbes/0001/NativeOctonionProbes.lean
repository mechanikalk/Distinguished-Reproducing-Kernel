import NativeOctonionFano
import NativeSampling

/-! The compact affine kernel is the norm-weighted translate of the
ordered product x times the octonionic conjugate of y. The probe labels
are on a scalar line and the sample x has all eight coordinates free. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeOctonion
open NativeCompletedScalarAlgebra
open NativeSampling (Nonneg)

def shift (x : Horizontal) : Horizontal := (1+x.1,x.2)

def weight (x : Horizontal) : Horizontal := scale (normSq x) x

def kernel (x y : Horizontal) : Horizontal := weight (shift (octMul x (octConj y)))

theorem normSq_nonneg (x : Horizontal) (hx : IsReal x) : Nonneg (normSq x) := by
  rw [normSq_real_sum x hx]
  repeat first | apply Nonneg.add | apply Nonneg.norm

theorem scale_e (s t : Scalar) : scale s (e t)=e (s*t) := by
  apply Prod.ext
  · rfl
  · funext i
    simp only [scale,e,zeroVec]
    grind only

theorem scale_zero (x : Horizontal) : scale 0 x=e 0 := by
  apply Prod.ext
  · change 0*x.1=0
    grind only
  · funext i
    change 0*x.2 i=0
    grind only

theorem scale_one (x : Horizontal) : scale 1 x=x := by
  apply Prod.ext
  · change 1*x.1=x.1
    grind only
  · funext i
    change 1*x.2 i=x.2 i
    grind only

theorem weight_e (t : Scalar) : weight (e t)=e (t^3) := by
  rw [weight,scale_e]
  apply congrArg e
  simp only [e,normSq,gram,zeroVec]
  grind only

theorem kernel_e_right (x : Horizontal) (t : Scalar) :
    kernel x (e t)=weight (shift (scale t x)) := by
  rw [kernel,octConj_e,octMul_e_right]

theorem kernel_e_left (x : Horizontal) (t : Scalar) :
    kernel (e t) x=octConj (kernel x (e t)) := by
  rw [kernel_e_right,kernel,octMul_e_left,← octConj_scale]
  have hc (z : Horizontal) : shift (octConj z)=octConj (shift z) := rfl
  rw [hc,weight,weight,normSq_conj,octConj_scale]

theorem normSq_affine (x : Horizontal) (t : Scalar) :
    normSq (shift (scale t x))=1+2*t*x.1+t^2*normSq x := by
  simp only [shift,normSq,scale,gram]
  grind only

theorem kernel_zero_right (x : Horizontal) : kernel x (e 0)=e 1 := by
  rw [kernel_e_right,scale_zero,show shift (e 0)=e (1+0) from rfl,weight_e]
  apply congrArg e
  grind only

theorem kernel_zero_left (x : Horizontal) : kernel (e 0) x=e 1 := by
  rw [kernel_e_left,kernel_zero_right,octConj_e]

theorem diagonal_product_full (x : Horizontal) (t : Scalar) :
    octMul (kernel (e t) x) (kernel x (e t))=e ((1+2*t*x.1+t^2*normSq x)^3) := by
  rw [kernel_e_left,conjugate_product,kernel_e_right,weight,normSq_scale,normSq_affine]
  apply congrArg e
  have h (a : Scalar) : a^2*a=a^3 := by grind only
  exact h _

theorem origin_product (x : Horizontal) (t : Scalar) :
    (octMul (kernel (e 0) x) (kernel x (e t))).1 =
      (1+2*t*x.1+t^2*normSq x)*(1+t*x.1) := by
  rw [kernel_zero_left,octMul_e_left,scale_one,kernel_e_right,weight,normSq_affine]
  rfl

theorem diagonal_product (x : Horizontal) (t : Scalar) :
    (octMul (kernel (e t) x) (kernel x (e t))).1 = (1+2*t*x.1+t^2*normSq x)^3 := by
  rw [diagonal_product_full]
  rfl

theorem origin_target (t : Scalar) : (kernel (e 0) (e t)).1=1 := by
  rw [kernel_zero_left]
  rfl

theorem diagonal_target_full (t : Scalar) : kernel (e t) (e t)=e ((1+t^2)^3) := by
  rw [kernel_e_right,scale_e,show shift (e (t*t))=e (1+t*t) from rfl,weight_e]
  rw [show t*t=t^2 by grind only]

theorem diagonal_target (t : Scalar) : (kernel (e t) (e t)).1=(1+t^2)^3 := by
  rw [diagonal_target_full]
  rfl

end Concise.NativeOctonion
