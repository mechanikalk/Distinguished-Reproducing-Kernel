import NativeDirectionCube

/-! At consecutive arguments with equal cubes, unequal inputs force
the sum of one input and the other shifted by the unit to vanish.
Applying this twice would make the second mark the origin. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis)
open Seed (ReciprocalPanel NoReturn Cube)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c d u v w k s t j : X}
variable (p : ReciprocalPanel Q e f i)
include p

namespace Interpolation

theorem crossed (ab : Plus Q e f a b u) (cd : Plus Q e f c d v)
    (ac : Plus Q e f a c s) (bd : Plus Q e f b d t) (uv : Plus Q e f u v w) :
    Plus Q e f s t w := by
  obtain ⟨_,m,r,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,bv⟩ := m.sum_exists ho ((m.vertical ho).mpr ab).axes.2.1 cd.1
  have cs := m.regroup r pr p.no_box cd (m.commute ho bd) (m.commute ho bv)
  have ax := m.regroup r pr p.no_box ab bv uv
  exact m.commute ho (m.regroup r pr p.no_box (m.commute ho cs) (m.commute ho ac) (m.commute ho ax))

theorem shift_product (ua : Plus Q e f u j a) (vb : Plus Q e f v j b)
    (kb : Plus Q e f u b k) (uv : Times Q e f u v x) (ab : Times Q e f a b y)
    (dk : Times Q e f j k z) : Plus Q e f x z y := by
  obtain ⟨_,m,r,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have ru := ((m.vertical ho).mpr ua).axes.1
  have rj := ((m.vertical ho).mpr ua).axes.2.1
  obtain ⟨_,ub⟩ := m.product_exists r pr ru vb.1
  obtain ⟨_,ud⟩ := m.product_exists r pr ru rj
  obtain ⟨_,db⟩ := m.product_exists r pr rj vb.1
  have pre := m.left_dist r pr p.no_box vb uv ud ub
  have last := m.right_dist r pr p.no_box ua ub db ab
  have terms := m.left_dist r pr p.no_box kb (p.drawing_comm ud) db dk
  exact m.regroup r pr p.no_box pre terms last

theorem four (fresh : NoReturn Q e) (two : Plus Q e f e e t)
    (kk : Plus Q e f k k s) (ss : Plus Q e f s s k) : Origin Q k := by
  obtain ⟨_,m,r,v⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have rk := ((m.vertical ho).mpr kk).axes.1
  obtain ⟨_,three⟩ := m.sum_exists ho two.1 (.inl rfl)
  have nt := fresh (p.mark_unit.step ((p.plus_iff _ _ _).mpr two))
    ((p.plus_iff _ _ _).mpr three)
  obtain ⟨_,double⟩ := m.product_exists r v two.1 rk
  obtain ⟨_,triple⟩ := m.product_exists r v three.1 rk
  have dk := m.right_dist r v p.no_box two (m.one_times rk) (m.one_times rk) double
  have tk := m.right_dist r v p.no_box three (m.single ho dk kk ▸ double) (m.one_times rk) triple
  have fix := m.regroup r v p.no_box kk (m.commute ho tk) ss
  have zero := m.cancel ho fix (m.plus_zero rk ho)
  rcases m.origin_split r rk with ok|nk
  · exact ok
  · exact False.elim (((m.product_nonzero r v triple).mpr ⟨nt,nk⟩) (zero.symm ▸ ho))

theorem middle (fresh : NoReturn Q e) (ne : x≠y)
    (xa : Plus Q e f x e a) (yb : Plus Q e f y e b) (xb : Plus Q e f x b k)
    (cx : Cube Q e x z) (cy : Cube Q e y z) (ca : Cube Q e a w) (cb : Cube Q e b w) :
    Origin Q k := by
  obtain ⟨_,m,r,t⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have rx := ((m.vertical ho).mpr xa).axes.1
  have ry := ((m.vertical ho).mpr yb).axes.1
  have nab : a≠b := fun eq => ne (m.cancel ho (m.commute ho (eq ▸ xa)) (m.commute ho yb))
  obtain ⟨_,xy⟩ := m.sum_exists ho rx ry
  obtain ⟨_,ab⟩ := m.sum_exists ho xa.1 yb.1
  obtain ⟨_,pxy⟩ := m.product_exists r t rx ry
  obtain ⟨_,pab⟩ := m.product_exists r t xa.1 yb.1
  have s2 := cube_defect p cx cy ne xy pxy
  have t2 := cube_defect p ca cb nab ab pab
  obtain ⟨_,two⟩ := m.sum_exists ho (x:=e) (y:=e) (.inl rfl) (.inl rfl)
  obtain ⟨_,kk⟩ := m.sum_exists ho xb.1 xb.1
  have ya := m.regroup r t p.no_box yb (m.commute ho xa) (m.commute ho xb)
  have inc := crossed p xa yb xy two ab
  have st := crossed p xb ya xy (m.commute ho ab) kk
  obtain ⟨_,fourK⟩ := m.product_exists r t two.1 kk.1
  have first := shift_product p xa yb xb pxy pab (m.one_times xb.1)
  have second := shift_product p inc inc st s2 t2 fourK
  have sum := m.right_dist r t p.no_box two (m.one_times kk.1) (m.one_times kk.1) fourK
  exact four p fresh two kk ((m.cancel ho second first) ▸ sum)

end Interpolation

theorem interpolate_fresh (fresh : NoReturn Q e)
    (add : Plus Q e f x e a) (add' : Plus Q e f y e b)
    (sub : Plus Q e f c e x) (sub' : Plus Q e f d e y)
    (k : Cube Q e x z) (l : Cube Q e y z) (kp : Cube Q e a w) (lp : Cube Q e b w)
    (km : Cube Q e c u) (lm : Cube Q e d u) : x=y := by
  obtain ⟨_,m,r,_⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  rcases m.axis_split r sub.1 sub'.1 with eq|ne
  · exact eq
  have ncd : c≠d := fun eq => ne (m.single ho (eq ▸ sub) sub')
  obtain ⟨_,xb⟩ := m.sum_exists ho sub.1 add'.1
  obtain ⟨_,cy⟩ := m.sum_exists ho ((m.vertical ho).mpr sub).axes.1 sub'.1
  have z1 := Interpolation.middle p fresh ne add add' xb k l kp lp
  have z2 := Interpolation.middle p fresh ncd sub sub' cy km lm k l
  obtain ⟨_,two⟩ := m.sum_exists ho (x:=e) (y:=e) (.inl rfl) (.inl rfl)
  have step := Interpolation.crossed p sub add' cy two xb
  have eq := m.single ho step (m.commute ho (m.plus_zero two.1 z2))
  exact False.elim (fresh p.mark_unit ((p.plus_iff _ _ _).mpr two) (eq ▸ z1))

theorem interpolate (clean : ∀ x, ¬ Q x x)
    (add : Plus Q e f x e a) (add' : Plus Q e f y e b)
    (sub : Plus Q e f c e x) (sub' : Plus Q e f d e y)
    (k : Cube Q e x z) (l : Cube Q e y z) (kp : Cube Q e a w) (lp : Cube Q e b w)
    (km : Cube Q e c u) (lm : Cube Q e d u) : x=y :=
  interpolate_fresh p (p.no_return clean) add add' sub sub' k l kp lp km lm

#print axioms Interpolation.crossed
#print axioms Interpolation.shift_product
#print axioms Interpolation.four
#print axioms Interpolation.middle
#print axioms interpolate_fresh
#print axioms interpolate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
