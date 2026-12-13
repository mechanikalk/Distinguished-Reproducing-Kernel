import NativePairedActionsBase

/-! Moving a factor through an ordered product also moves it through a
cube. The same relation survives addition of the unit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open NativeIncidencePlane (Origin Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o a b c i j k r t u v w x y : X}
variable (p : Spine Q e f o)
include p

theorem commute_product (xa : Times Q e f x a t) (ay : Times Q e f a y t)
    (ua : Times Q e f u a w) (av : Times Q e f a v w)
    (xu : Times Q e f x u b) (yv : Times Q e f y v c)
    (ba : Times Q e f b a r) : Times Q e f a c r := by
  obtain ⟨_,xw⟩ := p.product (product_axes xa).1 (product_axis ua)
  obtain ⟨_,ac⟩ := p.product (product_axes ay).1 (product_axis yv)
  have tv := p.associate xa av xw
  exact ((p.mul_assoc xu ua ba xw).trans (p.mul_assoc ay yv tv ac)).symm ▸ ac

theorem commute_cube (xa : Times Q e f x a t) (ay : Times Q e f a y t)
    (xx : Times Q e f x x i) (ix : Times Q e f i x b)
    (yy : Times Q e f y y j) (jy : Times Q e f j y c)
    (ba : Times Q e f b a r) : Times Q e f a c r := by
  obtain ⟨_,ia⟩ := p.product (product_axis xx) (product_axes xa).2
  have aj := commute_product p xa ay xa ay xx yy ia
  exact commute_product p ia aj xa ay ix jy ba

theorem conjugate_sum (ak : Times Q e f a k e) (ay : Times Q e f a y t)
    (tk : Times Q e f t k x) (ex : Plus Q e f e x i) (ey : Plus Q e f e y j)
    (ia : Times Q e f i a r) : Times Q e f a j r := by
  have ra := (product_axes ak).1
  have nk : ¬ Origin Q k := by
    intro hk
    obtain rfl := p.pin hk
    exact p.unit ((p.incidence.rays.single (p.times_zero_right ra) ak) ▸ p.origin)
  obtain ⟨_,xa⟩ := p.product (product_axis tk) ra
  obtain rfl := p.cancel_right nk (p.inverse_undo_right ak xa) tk
  obtain ⟨_,aj⟩ := p.product ra ey.1
  exact p.incidence.single p.moves (p.left_dist ey (p.unit_right ra) ay aj)
    (p.right_dist ex (p.unit_left ra) xa ia) ▸ aj

#print axioms commute_product
#print axioms commute_cube
#print axioms conjugate_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
