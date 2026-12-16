import NativeFramePairing

/-! Transfer the diagonal and the projected rays with their existential
witnesses. Only the output height needs conversion in the projection.
When the input column is zero, one representative is radial to the
auxiliary mark, excluding the negative premise for every representative. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

namespace VerticalUnit
variable (h : Three Q e f i) (unit : VerticalUnit Q e f g o t s)
include h unit

theorem across_sum (a b c d : X) :
    Across Q e g a b c d ↔ ∃ u, Plus Q e f a b u ∧ Plus Q e f c d u := by
  obtain ⟨_,p,_,_,_⟩ := h.ground
  constructor
  · rintro ⟨x,y,k,gx,gy,ck,same⟩
    obtain ⟨_,a1⟩ := p.sum_exists unit.zero gx.1 gx.2.1
    obtain ⟨_,a2⟩ := p.sum_exists unit.zero gy.1 gy.2.1
    have eq := probe_equal h (unit.corner h ck) same
      (unit.tilted_value h gx ck a1) (unit.tilted_value h gy ck a2)
    exact ⟨_,eq ▸ a1,a2⟩
  · rintro ⟨_,left,right⟩
    obtain ⟨_,_,_,x',_⟩ := id left
    obtain ⟨_,_,_,y',_⟩ := id right
    obtain ⟨x,gx⟩ := unit.tilted_grid h x'.1 x'.2.1
    obtain ⟨y,gy⟩ := unit.tilted_grid h y'.1 y'.2.1
    obtain ⟨k,gk⟩ := p.make _ _ (.inl rfl) unit.star.1
    have ck := unit.is_corner h gk
    exact ⟨x,y,k,gx,gy,ck,same_of_probe h gk (unit.tilted_value h gx ck left)
      (unit.tilted_value h gy ck right)⟩

theorem across_iff (a b c d : X) : Across Q e f a b c d ↔ Across Q e g a b c d := by
  obtain ⟨_,_,_,base⟩ := auxiliary_unit h (base_auxiliary h)
  exact (base.across_sum h a b c d).trans (unit.across_sum h a b c d).symm

theorem transversal : Transversal Q e g := by
  have p := h.ground.2.moves
  refine ⟨?_,fun a b c d across => (unit.across_iff h a b d c).mp
    (p.diagonal.flip _ _ _ _ ((unit.across_iff h _ _ _ _).mpr across))⟩
  intro a b c ha hb hc
  obtain ⟨d,eq⟩ := p.diagonal.cross a b c ha hb hc
  exact ⟨d,fun t => (unit.across_iff h a b c t).symm.trans (eq t)⟩

theorem rise : Rise Q e g := by
  obtain ⟨U,start,total,shift⟩ := h.ground.2.moves.rise
  exact ⟨U,start,total,fun _ _ _ _ _ _ along x y =>
    (unit.across_iff h _ _ _ _).mp (shift _ _ _ _ _ _
      ((unit.across_iff h _ _ _ _).mpr along) x y)⟩

omit h unit in
private theorem ray : RayPair Q e f e b a c ↔ Times Q e f a b c :=
  ⟨fun ⟨x,y,hx,hy,r⟩ => ⟨y,x,hy,hx,r⟩,fun ⟨x,y,hx,hy,r⟩ => ⟨y,x,hy,hx,r⟩⟩

theorem shear : Shear Q e g := by
  intro v b c d x y hv l r step
  have h1 := (unit.across_iff h _ _ _ _).mpr l
  have h2 := (unit.across_iff h _ _ _ _).mpr r
  have h3 := (unit.times_iff h _ _ _).mpr (ray.mp step)
  have result := h.ground.2.moves.shear _ _ _ _ _ _ hv h1 h2 (ray.mpr h3)
  exact ray.mpr ((unit.times_iff h _ _ _).mp (ray.mp result))

theorem column_nonzero (gz : Grid Q e g a b z)
    (outside : ¬ (Origin Q a ∧ Radial Q g z)) : ¬ Origin Q a := by
  intro ha
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain rfl := p.zero_unique ha unit.zero
  obtain ⟨_,fz,_⟩ := unit.convert h gz
  obtain ⟨w,fw,rad⟩ := height_radial h ha unit.grid fz.2.1
  exact p.grid_not_distinct r pr h.no_box fw fz (fun eq => outside ⟨ha,eq ▸ rad⟩)

theorem projection : Projection Q e g := by
  intro a b z l gz outside rl
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,fz,_⟩ := unit.convert h gz
  obtain ⟨u,y,fu,rad,one⟩ := pr _ _ _ _ fz (fun v => unit.column_nonzero h gz outside v.1) rl
  obtain ⟨v,gu,vt⟩ := unit.from_base h fu
  refine ⟨u,v,gu,rad,?_⟩
  intro z' w x gz' gx rx
  obtain ⟨_,fz',bt'⟩ := unit.convert h gz'
  obtain ⟨_,fz0,bt⟩ := unit.convert h gz
  obtain rfl := (p.point_labels r fz fz0).2
  obtain rfl := (p.full_rays r pr).single bt bt'
  obtain ⟨_,fx,wt⟩ := unit.convert h gx
  exact p.right_cancel r pr h.no_box (unit.nonzero h) (one _ _ _ fz' fx rx ▸ wt) vt

#print axioms across_iff
#print axioms transversal
#print axioms rise
#print axioms shear
#print axioms projection
end VerticalUnit
end Concise.NativeIncidenceDiagram.LocalBook.Profile
