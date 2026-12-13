import NativeSeedLinesScale

/-! Crossings, vertical motion and closure of every chord follow from
the same two kinds of probe-compatible motion. No marked endpoint
is needed for closure. -/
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

theorem diagonal (ck : Corner Q e f k) (gx : Grid Q e f a b x)
    (gy : Grid Q e f b a y) : Same Q k x y := by
  obtain ⟨_,ho⟩ := p.origin
  obtain ⟨_,h⟩ := m.shifts
  obtain ⟨v,gv,_⟩ := p.stands m ho gx.2.1
  obtain ⟨u,gu,_⟩ := p.stands m ho gx.1
  obtain ⟨z,az⟩ := h.total a v
  obtain ⟨w,aw⟩ := h.total u b
  have gz := p.mixed h.toProbeSum ho gx.1 gv az
  have fst := h.compatible p.unit (flip gu.2.2.1) ident aw (h.zero ho b).1
  have snd := h.compatible p.upright ident (p.height (p.axis ho gx.2.1)
    (p.axis ho (zero_axis ho))) aw (h.zero ho u).2
  obtain ⟨j,l,cj,rl,al,ul⟩ := gu.2.2.2
  have gw : Grid Q e f b a w :=
    ⟨gx.2.1,gx.1,flip fst,j,l,cj,rl,al,link snd ul⟩
  have same := h.compatible (p.nonzero ck) (p.corner_axis m ho ck gu)
    (flip (p.corner_axis m ho ck gv)) az aw
  exact link (fun t _ => (p.labels gx gz).1 t) (link same (fun t _ => (p.labels gw gy).1 t))

theorem lower (h : ProbeSum Q T) (ho : Origin Q o) (ck : Corner Q e f k) (x : X) :
    ∃ b v, Grid Q e f o b v ∧ Same Q k x v := by
  obtain ⟨a,b,gx⟩ := p.cover x
  obtain ⟨u,gu,_⟩ := p.stands m ho gx.1
  obtain ⟨v,gv,_⟩ := p.stands m ho gx.2.1
  obtain ⟨w,aw⟩ := h.total a v
  obtain ⟨z,az⟩ := h.total u v
  obtain ⟨_,_,gz⟩ := p.cover z
  have first := h.compatible p.unit gu.2.2.1 gv.2.2.1 (h.zero ho o).1 az
  have eq := p.first (p.axis ho (zero_axis ho)) gz first
  rw [← eq] at gz
  have gw := p.mixed h ho gx.1 gv aw
  refine ⟨_,_,gz,link (fun t _ => (p.labels gx gw).1 t) ?_⟩
  exact h.compatible (p.nonzero ck) (p.corner_axis m ho ck gu) ident aw az

theorem transversal : Transversal Q e f := by
  obtain ⟨o,ho⟩ := p.origin
  obtain ⟨_,h⟩ := m.shifts
  obtain ⟨k,ck⟩ := p.corner
  constructor
  · intro a b c ra rb rc
    obtain ⟨x,gx⟩ := p.make m ra rb
    obtain ⟨y,ay⟩ := h.onto c x
    obtain ⟨d,v,gv,same⟩ := p.lower m h.toProbeSum ho ck y
    obtain ⟨w,aw⟩ := h.total c v
    have gw := p.mixed h.toProbeSum ho rc gv aw
    have wx := h.compatible (p.nonzero ck) ident same ay aw
    refine ⟨d,fun t => ⟨?_,fun eq => eq.symm ▸ (p.across ck gx gw).mpr wx⟩⟩
    intro across
    obtain ⟨u,gu,_⟩ := p.stands m ho across.axes.2.2.2
    obtain ⟨z,az⟩ := h.total c u
    have gz := p.mixed h.toProbeSum ho rc gu az
    have zx := flip ((p.across ck gx gz).mp across)
    have uv := h.back (p.nonzero ck) az aw (link zx wx)
    exact p.corner_unique m ck gu.2.1 gv.2.1
      (link (p.corner_axis m ho ck gu) (link uv (flip (p.corner_axis m ho ck gv))))
  · rintro a b c d ⟨x,y,j,gx,gy,cj,same⟩
    obtain ⟨v,gv⟩ := p.make m gy.2.1 gy.1
    exact ⟨_,_,_,gx,gv,cj,link same (p.diagonal m cj gy gv)⟩

theorem rise : Rise Q e f := by
  obtain ⟨o,ho⟩ := p.origin
  obtain ⟨T,h⟩ := m.shifts
  let U := fun a b => ∃ x y, Grid Q e f o a x ∧ Grid Q e f o b y ∧ T x f y
  have gf := p.mark ho
  have applyU {a b c x y} (gx : Grid Q e f a b x) (g : U b c) (r : T x f y) :
      Grid Q e f a c y := by
    obtain ⟨_,_,gy⟩ := p.cover y
    obtain ⟨_,_,gu,gv,mv⟩ := g
    have fst := p.first gx gy (h.compatible p.unit ident gf.2.2.1 (h.zero ho x).2 r)
    have snd := p.second m gv gy (h.compatible p.upright (p.height gu gx) ident mv r)
    exact fst.symm ▸ snd.symm ▸ gy
  refine ⟨U,?_,?_,?_⟩
  · intro z hz
    have r : Same Q e o z :=
      fun t _ => ⟨fun edge => False.elim (ho t edge),fun edge => False.elim (hz t edge)⟩
    obtain rfl := p.unique ho (zero_axis ho) (zero_axis hz) r
    exact ⟨o,f,p.axis ho (zero_axis ho),gf,(h.zero ho f).1⟩
  · intro a ra
    obtain ⟨x,gx,_⟩ := p.stands m ho ra
    obtain ⟨y,r⟩ := h.total x f
    obtain ⟨_,_,gy⟩ := p.cover y
    have eq := p.first gx gy (h.compatible p.unit ident gf.2.2.1 (h.zero ho x).2 r)
    rw [← eq] at gy
    exact ⟨_,_,_,gx,gy,r⟩
  · rintro a b c d u v ⟨x,y,k,gx,gy,ck,same⟩ bu dv
    obtain ⟨_,l⟩ := h.total x f
    obtain ⟨_,r⟩ := h.total y f
    exact ⟨_,_,_,applyU gx bu l,applyU gy dv r,ck,h.compatible (p.nonzero ck) same ident l r⟩

omit m in
theorem chord (xy : Q x y) (zy : Q z y) : Same Q y x z := by
  intro t rt
  exact ⟨fun edge => p.concurrent xy edge rt ▸ zy,fun edge => p.concurrent zy edge rt ▸ xy⟩

theorem lines (xy : Q x y) (zy : Q z y) (az : AddPoint Q e f x w z)
    (mul : Scale Q e f a w u) (av : AddPoint Q e f x u v) : Q v y := by
  obtain ⟨o,ho⟩ := p.origin
  have ny : ¬ Origin Q y := by
    intro h
    have r : Radial Q e y := zero_axis h
    exact h x ((p.reverse x y (.inl r)).mp xy)
  have t := p.point_sum m
  have zero := (t.zero ho x).2
  have base := t.back ny az zero (p.chord zy xy)
  obtain ⟨_,h,da⟩ := m.dilations _ mul.1
  obtain ⟨_,dw,row⟩ := p.realize_scale m h da mul
  have null := h.compatible ny base dw (p.origin_image m h da ho)
  have shift := t.compatible ny ident (link (fun k _ => (row k).symm) null) av zero
  exact (shift y (.inl rfl)).mpr xy

theorem pencils : LeanPencils Q e f :=
  ⟨p.cover,p.strip,fun x a r => (p.reverse x a (.inl r)).mp,
    fun _ _ _ _ _ _ _ _ => p.swap m,
    fun _ _ _ _ _ _ _ _ => p.lines m⟩

end Incidence

theorem moves (p : Incidence Q e f) (m : Movements Q e) : PencilMoves Q e f :=
  ⟨p.pencils m,p.transversal m,p.rise m,p.shear m⟩

#print axioms Incidence.transversal
#print axioms Incidence.rise
#print axioms Incidence.lines
#print axioms Incidence.pencils
#print axioms moves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

