import NativePairedActionsWindow

/-! Each width is the two-sided inverse of its translated point.
In the width difference the displacement stays between the two widths. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x h w u v t d r : X}
variable (p : Spine Q e f o)
include p

theorem width_iff (ex : Plus Q e f e x h) : Width Q e x w ↔ Times Q e f h w e := by
  constructor
  · rintro ⟨_,s,j⟩
    have xw := (send_iff p).mp s
    have rw := (product_axes xw).2
    obtain ⟨_,hw⟩ := p.product ex.1 rw
    exact p.incidence.single p.moves (p.right_dist ex (p.unit_left rw) xw hw)
      ((join_iff p).mp j) ▸ hw
  · intro hw
    have rw := (product_axes hw).2
    obtain ⟨_,xw⟩ := p.product ((join_iff p).mpr ex).2.1 rw
    exact ⟨_,(send_iff p).mpr xw,(join_iff p).mpr (p.right_dist ex (p.unit_left rw) xw hw)⟩

theorem Width.nonzero (g : Width Q e x w) : ¬ Origin Q w := by
  obtain ⟨_,s,j⟩ := g
  have xw := (send_iff p).mp s
  intro hw
  obtain rfl := p.pin hw
  obtain rfl := p.incidence.rays.single xw (p.times_zero_right (product_axes xw).1)
  have oo := (Seed.moves p.incidence p.moves).plus_zero (zero_axis p.origin) p.origin
  exact p.unit (p.incidence.single p.moves oo ((join_iff p).mp j) ▸ p.origin)

theorem Width.reverse (g : Width Q e x w) (ex : Plus Q e f e x h) : Times Q e f w h e := by
  have hw := (width_iff p ex).mp g
  obtain ⟨_,_,_,inv,_,single⟩ := p.two_sided_inverse (product_axes hw).2 (g.nonzero p)
  exact (single _ (.inr hw)).symm ▸ inv

theorem Chord.formula (ch : Chord Q e x w u v t d) (vt : Times Q e f v t r) :
    Times Q e f r w d := by
  obtain ⟨wx,vu,xt,_,vd⟩ := ch
  have m := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  obtain ⟨_,ex⟩ := m.sum_exists p.origin one xt.1
  obtain ⟨_,eu⟩ := m.sum_exists p.origin one xt.2.2.1
  obtain ⟨_,ht⟩ := m.sum_exists p.origin ex.1 xt.2.1
  obtain rfl := p.plus_assoc ex ((join_iff p).mp xt) ht eu
  have hw := (width_iff p ex).mp wx
  have rv := (product_axes vt).1
  obtain ⟨_,vh⟩ := p.product rv ex.1
  have s := p.left_dist ht vh vt (vu.reverse p eu)
  have rw := (product_axes hw).2
  obtain ⟨_,prod⟩ := p.product (product_axis vt) rw
  have add := p.right_dist s (p.inverse_undo_right hw vh) prod (p.unit_left rw)
  exact m.cancel p.origin add ((join_iff p).mp vd) ▸ prod

#print axioms width_iff
#print axioms Width.nonzero
#print axioms Width.reverse
#print axioms Chord.formula
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
