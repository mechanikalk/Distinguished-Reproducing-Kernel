import NativeSeedLinesSum

/-! Dilation of the column through the unit determines the vertical
coordinate. Comparison in the diagonal transfers it to the first axis. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Same Corner AddPoint Plus Times)
open PencilMoves (zero_axis)
variable {X : Type} {Q D : X → X → Prop} {T : X → X → X → Prop}
variable {e f o a b c d j k x y z u v w t s : X}

namespace Incidence
variable (p : Incidence Q e f) (m : Movements Q e)
include p

include m

theorem axis_image (h : Dilation Q D) (da : D e a) (rx : Radial Q e x)
    (du : D x u) : Radial Q e u := by
  obtain ⟨_,ho⟩ := p.origin
  obtain ⟨_,_,gu⟩ := p.cover u
  have eq := p.second m gu (p.axis ho (h.ray da))
    (h.compatible p.upright (p.height (p.axis ho rx) (p.axis ho (.inl rfl))) du da)
  rw [eq] at gu
  exact (p.strip _ _ _ ho gu).symm ▸ gu.1

theorem origin_image (h : Dilation Q D) (da : D e a) (ho : Origin Q o) : D o o := by
  obtain ⟨u,du⟩ := h.total o
  obtain ⟨v,dv⟩ := h.total f
  have ru := p.axis_image m h da (zero_axis ho) du
  have same := h.compatible p.unit (p.mark ho).2.2.1 du dv
  exact (p.first (p.axis ho ru) (p.image ho h da dv) same) ▸ du

theorem vertical_product (h : Dilation Q D) (da : D e a) (du : D x u)
    (gx : Grid Q e f b c x) (gu : Grid Q e f d t u) : Times Q e f a c t := by
  obtain ⟨k,gk⟩ := p.make m (.inl rfl) gx.2.1
  obtain ⟨w,dw⟩ := h.total k
  obtain ⟨_,_,gw⟩ := p.cover w
  obtain ⟨_,ho⟩ := p.origin
  have first := p.first (p.axis ho (h.ray da)) gw (h.compatible p.unit gk.2.2.1 da dw)
  have next := p.second m gu gw (h.compatible p.upright (p.height gx gk) du dw)
  rw [← first,← next] at gw
  exact ⟨_,_,gw,gk,h.ray dw⟩

theorem product (h : Dilation Q D) (da : D e a) (rx : Radial Q e x)
    (du : D x u) : Times Q e f a x u := by
  obtain ⟨_,ho⟩ := p.origin
  obtain ⟨k,ck⟩ := p.corner
  obtain ⟨v,gv,_⟩ := p.stands m ho rx
  obtain ⟨w,dw⟩ := h.total v
  obtain ⟨_,_,gw⟩ := p.cover w
  have zero := p.first (p.axis ho (zero_axis ho)) gw
    (h.compatible p.unit gv.2.2.1 (p.origin_image m h da ho) dw)
  rw [← zero] at gw
  have same := h.compatible (p.nonzero ck) (p.corner_axis m ho ck gv) du dw
  have eq := p.corner_unique m ck (p.axis_image m h da rx du) gw.2.1
    (link same (flip (p.corner_axis m ho ck gw)))
  exact eq.symm ▸ p.vertical_product m h da dw gv gw

theorem products (h : Dilation Q D) (da : D e a) (du : D x u)
    (gx : Grid Q e f b c x) (gu : Grid Q e f d t u) :
    Times Q e f a b d ∧ Times Q e f a c t := by
  obtain ⟨_,ho⟩ := p.origin
  obtain ⟨v,dv⟩ := h.total b
  have eq := p.first (p.axis ho (p.axis_image m h da gx.1 dv)) gu
    (h.compatible p.unit gx.2.2.1 dv du)
  exact ⟨eq ▸ p.product m h da gx.1 dv,p.vertical_product m h da du gx gu⟩

theorem projective_times (x y z : X) : ProjectiveTimes Q e x y z ↔ Times Q e f x y z := by
  constructor
  · rintro ⟨_,ry,_,_,h,dx,dy⟩
    exact p.product m h dx ry dy
  · intro mul
    obtain ⟨_,_,g,k,_⟩ := id mul
    obtain ⟨_,h,dx⟩ := m.dilations _ g.1
    obtain ⟨u,du⟩ := h.total y
    have eq := p.rays.single (p.product m h dx k.2.1 du) mul
    exact ⟨g.1,k.2.1,g.2.1,_,h,dx,eq ▸ du⟩

theorem realize_scale (h : Dilation Q D) (da : D e a) (mul : Scale Q e f a x y) :
    ∃ w, D x w ∧ SameRow Q w y := by
  obtain ⟨_,_,_,_,_,gx,ab,ac,gy⟩ := mul
  obtain ⟨w,dw⟩ := h.total x
  obtain ⟨_,_,gw⟩ := p.cover w
  obtain ⟨u,v⟩ := p.products m h da dw gx gw
  obtain rfl := p.rays.single u ab
  obtain rfl := p.rays.single v ac
  exact ⟨w,dw,(p.labels gw gy).1⟩

theorem projective_scale (x y z : X) : ProjectiveScale Q e x y z ↔ Scale Q e f x y z := by
  constructor
  · rintro ⟨rx,_,w,h,dx,dw,same⟩
    obtain ⟨_,_,gy⟩ := p.cover y
    obtain ⟨_,_,gw⟩ := p.cover w
    obtain ⟨_,_,gz⟩ := p.cover z
    obtain ⟨rfl,rfl⟩ := p.coords m gw gz same
    obtain ⟨u,v⟩ := p.products m h dx dw gy gw
    exact ⟨rx,_,_,_,_,gy,u,v,gz⟩
  · intro mul
    obtain ⟨_,h,dx⟩ := m.dilations x mul.1
    obtain ⟨w,dw,eq⟩ := p.realize_scale m h dx mul
    exact ⟨mul.1,_,w,h,dx,dw,eq⟩

theorem shear : Shear Q e f := by
  rintro o b c d u v ho eax cax ⟨x,y,gx,gy,r⟩
  obtain ⟨_,h,dc⟩ := m.dilations c gy.1
  obtain ⟨z,dz⟩ := h.total x
  obtain ⟨_,_,gz⟩ := p.cover z
  have fst := p.first (p.axis ho gy.1) gz (h.compatible p.unit gx.2.2.1 dc dz)
  have snd := p.rays.single (p.vertical_product m h dc dz gx gz) ⟨_,_,gy,gx,r⟩
  rw [← fst,snd] at gz
  obtain ⟨l,gl,_⟩ := p.stands m ho eax.axes.2.2.2
  obtain ⟨w,dw⟩ := h.total l
  obtain ⟨_,_,gw⟩ := p.cover w
  have zero := p.first (p.axis ho (zero_axis ho)) gw
    (h.compatible p.unit gl.2.2.1 (p.origin_image m h dc ho) dw)
  rw [← zero] at gw
  obtain ⟨k,ck⟩ := p.corner
  obtain ⟨j,gj,_⟩ := p.stands m ho cax.axes.2.2.2
  have left := h.compatible (p.nonzero ck) ((p.across ck gx gl).mp eax) dz dw
  have right := (p.across ck gz gj).mp cax
  have eq := p.corner_unique m ck gw.2.1 gj.2.1 (link (p.corner_axis m ho ck gw)
    (link (flip left) (link right (flip (p.corner_axis m ho ck gj)))))
  have mult := p.vertical_product m h dc dw gl gw
  rw [eq] at mult
  obtain ⟨_,_,g,k,r⟩ := mult
  exact ⟨_,_,k,g,r⟩

end Incidence
#print axioms Incidence.projective_times
#print axioms Incidence.projective_scale
#print axioms Incidence.shear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

