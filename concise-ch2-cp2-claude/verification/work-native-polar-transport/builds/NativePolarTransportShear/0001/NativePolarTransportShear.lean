import NativePolarTransportAdd
import NativePolarTransportCommute

/-! Compare two unit-area pairs with the same vertical shear. Their output areas differ by the two orders of multiplication of the coordinates. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

open NativeIncidencePlane (Pairing)

def Consistent (Q : X → X → Prop) (e f : X) :=
  ∀ o x b, Origin Q o → Grid Q e f o b x → ∃ z, ∀ u v r s c,
    Stretch Q e f x e u r → Stretch Q e f x e v s →
    Area Q e f u v e → Area Q e f r s c → z=c

theorem shear_first (p : Spine Q e f o) (a : Anchor Q e)
    (g : Grid Q e f t k u) : Pairing Q e f u e t := by
  have m := Seed.moves p.incidence p.moves
  exact ⟨_,_,_,_,_,_,_,_,g,p.row_zero (.inl rfl),
    adjoint_conjugate p a (adjoint_unit p),adjoint_conjugate p a (adjoint_zero p),
    p.unit_right g.1,p.times_zero_right g.2.1,m.plus_zero g.1 p.origin⟩

theorem shear_step (p : Spine Q e f o) (a : Anchor Q e) (bse : Grid Q e f o b x)
    (g : Grid Q e f t k u) (h : Grid Q e f t w v) (tb : Times Q e f t b l)
    (add : Plus Q e f k l w) : Stretch Q e f x e u v := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨y,gy⟩ := p.incidence.make p.moves (zero_axis p.origin) (product_axis tb)
  exact ⟨t,shear_first p a g,y,⟨g.1,_,_,_,_,bse,p.times_zero_right g.1,tb,gy⟩,
    v,⟨_,_,_,_,_,_,g,gy,m.plus_zero g.1 p.origin,add,h⟩,
    e,⟨o,shear_first p a bse,m.plus_zero (.inl rfl) p.origin⟩,
    ⟨.inl rfl,_,_,_,_,h,p.unit_left g.1,p.unit_left h.2.1,h⟩⟩

theorem consistent_comm (p : Spine Q e f o) (a : Anchor Q e) (h : Consistent Q e f) :
    Abelian Q e f := by
  intro t b l tb
  have m := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  obtain ⟨rt,rb⟩ := product_axes tb
  obtain ⟨x,gx⟩ := p.incidence.make p.moves (zero_axis p.origin) rb
  obtain ⟨_,unif⟩ := h o x b p.origin gx
  obtain ⟨r,gr⟩ := p.incidence.make p.moves one rb
  have ge := p.row_zero one
  have gf := p.incidence.mark p.origin
  have zo := m.commute p.origin (m.plus_zero one p.origin)
  have ee := p.unit_left one
  have se := shear_step p a gx ge gr (p.unit_left rb)
    (m.commute p.origin (m.plus_zero rb p.origin))
  have sf := shear_step p a gx gf gf (p.times_zero_left rb) (m.plus_zero one p.origin)
  have ef : Area Q e f e f e := ⟨_,_,_,_,_,_,ge,gf,ee,p.times_zero_left gf.1,zo⟩
  have rf : Area Q e f r f e := ⟨_,_,_,_,_,_,gr,gf,ee,p.times_zero_right rb,zo⟩
  have fixed := unif e f r f e se sf ef rf
  obtain ⟨v,gv⟩ := p.incidence.make p.moves rt one
  obtain ⟨w,add⟩ := m.sum_exists p.origin one (product_axis tb)
  obtain ⟨s,gs⟩ := p.incidence.make p.moves rt add.1
  have sv := shear_step p a gx gv gs tb add
  obtain ⟨j,bt⟩ := p.product rb rt
  obtain ⟨c,sub⟩ := m.solve p.origin (product_axis bt) add.1
  have ev : Area Q e f e v e := ⟨_,_,_,_,_,_,ge,gv,ee,p.times_zero_left rt,zo⟩
  have rs : Area Q e f r s c := ⟨_,_,_,_,_,_,gr,gs,p.unit_left add.1,bt,sub⟩
  have eq := (unif e v r s c se sv ev rs).symm.trans fixed
  rw [eq] at sub
  exact m.cancel p.origin (m.commute p.origin sub) add ▸ bt

theorem consistent_of_planar (d : Planar Q e f) : Consistent Q e f := by
  intro o x _ ho _
  have p := ((planar_iff.mp d).mobile ho).panel
  obtain ⟨z,v⟩ := AreaLaw.volume_total p x e
  refine ⟨z,?_⟩
  intro _ _ _ _ _ su sw a a'
  have mul := AreaLaw.wedge_image p v su sw a a'
  exact p.incidence.rays.single (p.moves.times_one p.reflection (product_axes mul).1) mul

#print axioms Consistent
#print axioms shear_first
#print axioms shear_step
#print axioms consistent_comm
#print axioms consistent_of_planar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
