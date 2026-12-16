import DesignChart
import DesignNodes
import DesignRotation

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.ClaudeModel.Design
open Fld
variable {F : Type} [Fld F]

/- Each summand now evaluates its input only at affine points.
   Normalization transfers the homogeneous scale into a norm weight. -/
def average (j : F) : (Pt F → F) → F :=
  transport (Lr j (Fld.inv two) (Fld.inv six)) (fun v => normalize (rotate v))
    (fun v => cu (rotate v).1)

theorem positive (j : F) : Positive (average j) := transported (Lr_pos _ _ _) _ _

theorem moved (v : P3 F) (h : first v ≠ 𝟘) : (rotate v).1 ≠ 𝟘 := by
  have p : Fld.inv (seven : F) ≠ 𝟘 := by
    intro eq
    have w := mulI (seven_ne (F:=F))
    rw [eq,mul_zero] at w
    exact Fld.one_ne_zero w.symm
  exact mul_ne h p

theorem rotate_kk (x y : P3 F) : kk (rotate x) (rotate y) = kk x y :=
  congrArg cu (rotate_hh x y)

theorem move_to_right (x y : P3 F) : kk (rotate x) y = kk x (rotate y) := by
  have g := rotate_kk x (rotate y)
  rw [rotate_rotate] at g
  exact g

/- Homogeneous inputs can still be arbitrary, including points at
   infinity. The middle point of each product is an affine point. -/
theorem reproduce {j : F} (hj : j*j = -𝟙) (hc : j† = -j) (x y : P3 F) :
    average j (fun w => kk x (up w) * kk (up w) y) = kk x y := by
  have p := Lr_reproduces hj hc (mulI two_ne) (mulI six_ne) (rotate x) (rotate y)
  refine Eq.trans ?_ (p.trans (rotate_kk x y))
  unfold average transport
  apply nodes hj hc
  intro v nz
  apply Eq.trans (normalized_value x (rotate v) y (moved v nz))
  rw [move_to_right x v,move_to_right v y]

#print axioms average
#print axioms positive
#print axioms moved
#print axioms rotate_kk
#print axioms move_to_right
#print axioms reproduce
end Concise.ClaudeModel.Design
