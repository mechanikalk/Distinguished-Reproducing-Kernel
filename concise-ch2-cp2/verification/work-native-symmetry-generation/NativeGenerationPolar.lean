import NativeGenerationBend

/-! A central second difference with centre zero vanishes. Hence all
opposite pairs have the same sum of readings. Regrouping the four
readings gives a polarization identity without a polynomial expansion. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

variable {F G D : X → X → Prop} {h n : X}
open Projective (plus times)
variable (p : ReciprocalPanel Q e f i) (cF : Curve Q e F)
include p cF

theorem opposite_outputs (ho : Origin Q o) (fo : F o d) (dd : Plus Q e f d d n)
    (neg : Plus Q e f y z o) (fy : F y a) (fz : F z b) : Plus Q e f a b n := by
  obtain ⟨_,l,g,r⟩ := p.toPanel
  obtain ⟨_,out⟩ := l.sum_exists ho (cF.axis fy).2 (cF.axis fz).2
  have step := l.commute ho (l.plus_zero (cF.axis fy).1 ho)
  obtain ⟨_,k,s⟩ := bend_fill p step (l.commute ho neg) fy fz fo out dd
  obtain ⟨_,one⟩ := bend_total p cF (.inl rfl) (cF.axis fy).1
  have eq := (l.full_rays g r).single (p.drawing_comm (bend_linear p cF one k))
    (p.mul_zero (bend_axes one).2.2 ho)
  exact l.single ho s (l.plus_zero dd.1 (eq.symm ▸ ho)) ▸ out

omit cF in
theorem rearrange {a' b' l' : X}
    (yy : Plus Q e f y y d) (yw : Plus Q e f y a' s)
    (wy : Plus Q e f a a' n) (yb : Plus Q e f y b' n)
    (ua : Plus Q e f u a v) (ub : Plus Q e f u b' t) (dv : Plus Q e f d b v)
    (ls : Plus Q e f l x s) (lt : Plus Q e f l l' t) : Plus Q e f x b l' := by
  obtain ⟨hb,m,g,r⟩ := p.toPanel
  obtain ⟨_,ho⟩ := g.origin
  obtain ⟨_,v'⟩ := m.sum_exists ho ua.1 ((p.plus_iff _ _ _).mpr wy).2.1
  have un := m.regroup g r hb ua wy v'
  have ty := Gap.ungroup p ub (m.commute ho yb) un
  obtain ⟨_,ys⟩ := m.sum_exists ho ((p.plus_iff _ _ _).mpr yy).1 yw.1
  have dw := Gap.ungroup p yy yw ys
  have other := Gap.swap p dv dw v'
  obtain ⟨_,sb⟩ := m.sum_exists ho yw.1 ((p.plus_iff _ _ _).mpr dv).2.1
  have eq := m.cancel ho (m.regroup g r hb ys sb other) (m.commute ho ty)
  obtain ⟨_,xb⟩ := m.sum_exists ho ((p.plus_iff _ _ _).mpr ls).2.1
    ((p.plus_iff _ _ _).mpr dv).2.1
  exact m.cancel ho (m.regroup g r hb ls xb (eq ▸ sb)) lt ▸ xb

/-- B(x,x−y) + B(y,2x) = B(x,x+y). -/
theorem polar (xx : Plus Q e f x x a) (xy : Plus Q e f x y b)
    (sub : Plus Q e f z y x) (first : Bend Q e F x z u)
    (cross : Bend Q e F y a v) (last : Bend Q e F x b w) :
    Plus Q e f u v w := by
  obtain ⟨hb,m,g,r⟩ := p.toPanel
  obtain ⟨o,ho⟩ := g.origin
  have rx := (bend_axes first).1
  have ry := (bend_axes cross).1
  obtain ⟨t,ay⟩ := m.sum_exists ho xx.1 ry
  obtain ⟨s,as'⟩ := m.solve ho xx.1 ry
  obtain ⟨l,xz⟩ := m.sum_exists ho rx (bend_axes first).2.1
  obtain ⟨k,yk⟩ := m.solve ho ry (zero_axis ho)
  have tx := m.regroup g r hb xx xy ay
  have ly := Gap.ungroup p xz sub xx
  have kb := m.commute ho (Gap.ungroup p xy yk (m.plus_zero rx ho))
  have rs := ((p.plus_iff _ _ _).mpr as').2.1
  obtain ⟨_,sl⟩ := m.sum_exists ho rs xz.1
  have back := Gap.ungroup p sl ly (m.commute ho as')
  have neg : Plus Q e f s l o := m.cancel ho (m.commute ho back) (m.plus_zero ry ho) ▸ sl
  obtain ⟨_,fx⟩ := cF.total _ rx
  obtain ⟨_,fy⟩ := cF.total _ ry
  obtain ⟨_,fo⟩ := cF.total _ (zero_axis ho)
  obtain ⟨_,ft⟩ := cF.total _ ay.1
  obtain ⟨_,fs⟩ := cF.total _ rs
  obtain ⟨_,fl⟩ := cF.total _ xz.1
  obtain ⟨_,fk⟩ := cF.total _ ((p.plus_iff _ _ _).mpr yk).2.1
  obtain ⟨_,xx'⟩ := m.sum_exists ho (cF.axis fx).2 (cF.axis fx).2
  obtain ⟨_,yy⟩ := m.sum_exists ho (cF.axis fy).2 (cF.axis fy).2
  obtain ⟨_,oo⟩ := m.sum_exists ho (cF.axis fo).2 (cF.axis fo).2
  obtain ⟨_,yl⟩ := m.sum_exists ho (cF.axis fy).2 (cF.axis fl).2
  obtain ⟨_,ts⟩ := m.sum_exists ho (cF.axis ft).2 (cF.axis fs).2
  obtain ⟨_,tk⟩ := m.sum_exists ho (cF.axis ft).2 (cF.axis fk).2
  have start := bend_read p cF xz (m.commute ho sub) fl fy fx (m.commute ho yl) xx' first
  have mid := bend_read p cF (m.commute ho ay) (m.commute ho as') ft fs fy ts yy cross
  have finish := bend_read p cF tx kb ft fk fx tk xx' last
  exact rearrange p yy yl (opposite_outputs p cF ho fo oo neg fs fl)
    (opposite_outputs p cF ho fo oo yk fy fk) ts tk mid start finish

#print axioms opposite_outputs
#print axioms rearrange
#print axioms polar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
