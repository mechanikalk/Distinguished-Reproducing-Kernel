import NativeSeedLinesGrid

/-! The two axis probes force the mixed sum. The diagonal probe then
determines both coordinates and the crossing of every column. -/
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

theorem mixed (h : ProbeSum Q T) (ho : Origin Q o) (ra : Radial Q e a)
    (gv : Grid Q e f o b v) (s : T a v x) : Grid Q e f a b x := by
  have ga := p.axis ho ra
  have go := p.axis ho (zero_axis ho)
  have first := h.compatible p.unit ident (flip gv.2.2.1) s (h.zero ho a).2
  have high := h.compatible p.upright (p.height ga go) ident s (h.zero ho v).1
  obtain ⟨k,w,ck,rw,bw,vw⟩ := gv.2.2.2
  exact ⟨ra,gv.2.1,flip first,k,w,ck,rw,bw,link high vw⟩

omit p in
theorem corner_grid (ck : Corner Q e f k) : Grid Q e f e e k :=
  ⟨.inl rfl,.inl rfl,ck.1,k,k,ck,.inl rfl,ck.1,ident⟩

theorem change_corner (cj : Corner Q e f j) (ck : Corner Q e f k)
    (g : Same Q j x y) : Same Q k x y := by
  have l := p.labels (corner_grid cj) (corner_grid ck)
  intro w r
  rcases r with rfl|r
  · exact (l.2 x).symm.trans ((g j (.inl rfl)).trans (l.2 y))
  · exact g w (.inr (fun ⟨z,u,v⟩ => r ⟨z,(l.1 z).mp u,v⟩))

theorem across (ck : Corner Q e f k) (gx : Grid Q e f a b x) (gy : Grid Q e f c d y) :
    Across Q e f a b c d ↔ Same Q k x y := by
  constructor
  · rintro ⟨u,v,j,gu,gv,cj,g⟩
    exact link (fun t _ => (p.labels gx gu).1 t)
      (link (p.change_corner cj ck g) (fun t _ => (p.labels gv gy).1 t))
  · exact fun g => ⟨x,y,k,gx,gy,ck,g⟩

include m

theorem make (ra : Radial Q e a) (rb : Radial Q e b) : ∃ x, Grid Q e f a b x := by
  obtain ⟨_,ho⟩ := p.origin
  obtain ⟨_,h⟩ := m.shifts
  obtain ⟨v,gv,_⟩ := p.stands m ho rb
  obtain ⟨x,s⟩ := h.total a v
  exact ⟨x,p.mixed h.toProbeSum ho ra gv s⟩

theorem corner_axis (ho : Origin Q o) (ck : Corner Q e f k)
    (gv : Grid Q e f o a v) : Same Q k a v := by
  intro t rt
  obtain ⟨b,_,gt⟩ := p.cover t
  have g : Grid Q e f b b t :=
    ⟨gt.1,gt.1,gt.2.2.1,k,t,ck,rt,gt.2.2.1,ident⟩
  have ga := p.axis ho gv.2.1
  exact ⟨p.swap m ga g gv g (.inl ho),fun edge => (p.reverse _ _ (.inl ga.1)).mp
    (p.swap m g gv g ga (.inr (.inl ho)) ((p.vert_reverse m ho gv t).mpr edge))⟩

theorem corner_unique (ck : Corner Q e f k) (ra : Radial Q e a)
    (rb : Radial Q e b) (g : Same Q k a b) : a=b := by
  obtain ⟨_,ho⟩ := p.origin
  apply p.unique ho ra rb
  intro t rt
  obtain ⟨_,h,dt⟩ := m.dilations t rt
  obtain ⟨w,dw⟩ := h.total k
  have same := h.compatible p.unit ck.1 dt dw
  have test {u} (ru : Radial Q e u) : Q u t ↔ Q u w :=
    (p.reverse _ _ (.inl ru)).symm.trans ((same u ru).trans (p.reverse _ _ (.inl ru)))
  exact (test ra).trans ((g w (h.ray dw)).trans (test rb).symm)

theorem compare (h : ProbeSum Q T) (ho : Origin Q o) (ck : Corner Q e f k)
    (ra : Radial Q e a) (rb : Radial Q e b) (rc : Radial Q e c)
    (ax : Same Q k a x) (by' : Same Q k b y) (cz : Same Q k c z)
    (az : T x y z) : Plus Q e f a b c := by
  obtain ⟨v,gv,_⟩ := p.stands m ho rb
  obtain ⟨w,aw⟩ := h.total a v
  exact ⟨rc,w,k,p.mixed h ho ra gv aw,ck,link
    (h.compatible (p.nonzero ck) ax (link (flip (p.corner_axis m ho ck gv)) by') aw az)
    (flip cz)⟩

theorem sum_coords (h : ProbeSum Q T) (gx : Grid Q e f a b x)
    (gy : Grid Q e f c d y) (gz : Grid Q e f u v z) (add : T x y z) :
    Plus Q e f a c u ∧ Plus Q e f b d v := by
  obtain ⟨o,ho⟩ := p.origin
  obtain ⟨k,ck⟩ := p.corner
  have go := p.axis ho (zero_axis ho)
  have oo := (h.zero ho o).1
  constructor
  · obtain ⟨w,aw⟩ := h.total a c
    obtain ⟨_,_,gw⟩ := p.cover w
    have eq := h.compatible p.upright (p.height (p.axis ho gx.1) go)
      (p.height (p.axis ho gy.1) go) aw oo
    have zero := p.second m gw go eq
    rw [zero] at gw
    obtain rfl := p.first gw gz (h.compatible p.unit gx.2.2.1 gy.2.2.1 aw add)
    obtain rfl := p.strip _ _ _ ho gw
    exact p.compare m h ho ck gx.1 gy.1 gz.1 ident ident ident aw
  · obtain ⟨r,gr,_⟩ := p.stands m ho gx.2.1
    obtain ⟨s,gs,_⟩ := p.stands m ho gy.2.1
    obtain ⟨w,aw⟩ := h.total r s
    obtain ⟨_,_,gw⟩ := p.cover w
    have eq := h.compatible p.unit (flip gr.2.2.1) (flip gs.2.2.1) aw oo
    have zero := p.first gw go eq
    rw [zero] at gw
    obtain rfl := p.second m gw gz (h.compatible p.upright (p.height gr gx) (p.height gs gy) aw add)
    exact p.compare m h ho ck gx.2.1 gy.2.1 gz.2.1
      (p.corner_axis m ho ck gr) (p.corner_axis m ho ck gs) (p.corner_axis m ho ck gw) aw

theorem determines (h : ProbeSum Q T) (add : T x y z) : AddPoint Q e f x y z := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨_,_,gz⟩ := p.cover z
  obtain ⟨ax,ay⟩ := p.sum_coords m h gx gy gz add
  exact ⟨_,_,_,_,_,_,gx,gy,ax,ay,gz⟩

theorem single (h : Plus Q e f a b c) (g : Plus Q e f a b d) : c=d := by
  obtain ⟨rc,x,k,gx,ck,hx⟩ := h
  obtain ⟨rd,y,j,gy,cj,hy⟩ := g
  exact p.corner_unique m ck rc rd (link (flip hx)
    (link (fun t _ => (p.labels gx gy).1 t) (p.change_corner cj ck hy)))

theorem realize (h : ProbeSum Q T) (add : AddPoint Q e f x y z) :
    ∃ w, T x y w ∧ SameRow Q w z := by
  obtain ⟨_,_,_,_,_,_,gx,gy,a,b,gz⟩ := add
  obtain ⟨w,aw⟩ := h.total x y
  obtain ⟨_,_,gw⟩ := p.cover w
  obtain ⟨u,v⟩ := p.sum_coords m h gx gy gw aw
  obtain rfl := p.single m u a
  obtain rfl := p.single m v b
  exact ⟨w,aw,(p.labels gw gz).1⟩

theorem point_sum : Reversible Q (AddPoint Q e f) := by
  obtain ⟨T,h⟩ := m.shifts
  have d {a b c} := p.determines m h.toProbeSum (x:=a) (y:=b) (z:=c)
  have r {a b c} := p.realize m h.toProbeSum (x:=a) (y:=b) (z:=c)
  refine ⟨⟨fun x y => (h.total x y).imp fun _ => d,fun ho x =>
    ⟨d (h.zero ho x).1,d (h.zero ho x).2⟩,?_⟩,fun x z => (h.onto x z).imp fun _ => d,?_⟩
  · intro k x u y v z w nk xs ys left right
    obtain ⟨_,a,ra⟩ := r left
    obtain ⟨_,b,rb⟩ := r right
    exact link (fun t _ => (ra t).symm) (link (h.compatible nk xs ys a b) (fun t _ => rb t))
  · intro k x y z u v nk left right same
    obtain ⟨_,a,ra⟩ := r left
    obtain ⟨_,b,rb⟩ := r right
    exact h.back nk a b (link (fun t _ => ra t) (link same (fun t _ => (rb t).symm)))

theorem intrinsic_sum (x y z : X) : AddPoint Q e f x y z ↔ IntrinsicSum Q x y z :=
  ⟨fun g => ⟨_,(p.point_sum m).toProbeSum,g⟩,fun ⟨_,h,g⟩ => p.determines m h g⟩

theorem projective_plus (x y z : X) : ProjectivePlus Q e x y z ↔ Plus Q e f x y z := by
  obtain ⟨o,ho⟩ := p.origin
  have h := p.point_sum m
  constructor
  · rintro ⟨rx,ry,rz,add⟩
    exact (p.sum_coords m h.toProbeSum (p.axis ho rx) (p.axis ho ry) (p.axis ho rz)
      ((p.intrinsic_sum m _ _ _).mpr add)).1
  · rintro ⟨rz,w,k,gw,ck,eq⟩
    have go := p.axis ho (zero_axis ho)
    have zero : Plus Q e f o o o := ⟨go.1,o,k,go,ck,ident⟩
    exact ⟨gw.1,gw.2.1,rz,(p.intrinsic_sum m _ _ _).mp
      ⟨_,_,_,_,_,_,p.axis ho gw.1,p.axis ho gw.2.1,⟨rz,w,k,gw,ck,eq⟩,zero,p.axis ho rz⟩⟩

end Incidence
#print axioms Incidence.point_sum
#print axioms Incidence.intrinsic_sum
#print axioms Incidence.projective_plus
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

