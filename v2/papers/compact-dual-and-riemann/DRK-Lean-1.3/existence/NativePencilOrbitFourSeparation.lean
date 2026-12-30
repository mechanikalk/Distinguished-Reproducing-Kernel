import ModelDilation

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

/-! ## NativeSeedLinesGrid -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Same Corner)
open PencilMoves (zero_axis)
variable {X : Type} {Q D : X → X → Prop} {T : X → X → X → Prop}
variable {e f o a b c d k x y z u v w t : X}

structure Movements (Q : X → X → Prop) (e : X) : Prop where
  shifts : ∃ T, Reversible Q T
  dilations : ∀ a, Radial Q e a → ∃ D, Dilation Q D ∧ D e a

/-- The calibration compares only two points on the vertical axis.
Repeated grid labels need only agree on incidence, in either argument. -/
structure Incidence (Q : X → X → Prop) (e f : X) : Prop where
  origin : ∃ o, Origin Q o
  unit : ¬ Origin Q e
  normal : Normal Q e f
  projection : Projection Q e f
  cover : ∀ x, ∃ a b, Grid Q e f a b x
  strip : ∀ a o x, Origin Q o → Grid Q e f a o x → x=a
  labels : ∀ {a b x y}, Grid Q e f a b x → Grid Q e f a b y →
    SameRow Q x y ∧ ∀ z, Q z x ↔ Q z y
  reverse : ∀ x a, Radial Q e a ∨ Radial Q f a → (Q x a ↔ Q a x)
  calibration : ∀ {o a b x y}, Origin Q o → Grid Q e f o a x → Grid Q e f o b y →
    (Q x y ↔ Q a b)
  concurrent : ∀ {x y z}, Q x y → Q x z → Radial Q y z → y=z

namespace Incidence
variable (p : Incidence Q e f)
include p

theorem corner : ∃ k, Corner Q e f k := by
  obtain ⟨_,_,_,_,_,k,_,ck,_⟩ := p.cover e
  exact ⟨k,ck⟩

theorem mark (ho : Origin Q o) : Grid Q e f o e f := by
  obtain ⟨k,ck⟩ := p.corner
  refine ⟨zero_axis ho,.inl rfl,?_,k,k,ck,.inl rfl,ck.1,ck.2⟩
  exact fun t rt => ⟨fun edge => False.elim (ho _ edge),
    fun edge => False.elim (p.normal t rt ((p.reverse f t (.inl rt)).mp edge))⟩

theorem rays : Rays Q e f := ⟨p.unit,fun _ => p.mark,p.projection⟩

theorem vertical (ho : Origin Q o) (r : Radial Q f x) : Same Q e o x := by
  obtain ⟨a,b,g⟩ := p.cover x
  have zero : Origin Q a := by
    intro y hit
    obtain ⟨_,_,_,_,height⟩ := p.projection a b x o g (fun h => h.1 y hit) (zero_axis ho)
    have u := height _ _ _ g (p.mark ho) r
    obtain ⟨k,ck⟩ := p.corner
    have ro : Radial Q k o := zero_axis ho
    have go : Grid Q e f o o o := ⟨zero_axis ho,zero_axis ho,ident,k,o,ck,ro,ident,ident⟩
    have v := height _ _ _ g go (.inr (fun ⟨_,edge,_⟩ => ho _ edge))
    exact p.unit ((u.trans v.symm).symm ▸ ho)
  exact fun t rt => ⟨fun edge => False.elim (ho _ edge),
    fun edge => False.elim (zero _ ((g.2.2.1 t rt).mpr edge))⟩

theorem axis (ho : Origin Q o) (ra : Radial Q e a) : Grid Q e f a o a := by
  obtain ⟨k,ck⟩ := p.corner
  refine ⟨ra,zero_axis ho,ident,k,o,ck,zero_axis ho,ident,?_⟩
  intro t rt
  exact ⟨fun g => False.elim (ho a ((p.vertical ho rt a ra).mpr
    ((p.reverse t a (.inl ra)).mpr g))),fun g => False.elim (ho _ g)⟩

theorem unique (ho : Origin Q o) (ra : Radial Q e a) (rb : Radial Q e b)
    (g : Same Q e a b) : a=b := by
  have gb : Grid Q e f b o a :=
    ⟨rb,zero_axis ho,flip g,(p.axis ho ra).2.2.2⟩
  exact p.strip _ _ _ ho gb

theorem first (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (g : Same Q e x y) : a=c := by
  obtain ⟨_,ho⟩ := p.origin
  exact p.unique ho gx.1 gy.1 (link gx.2.2.1 (link g (flip gy.2.2.1)))

theorem upright : ¬ Origin Q f := by
  intro hf
  have re : Radial Q e e := .inl rfl
  obtain ⟨k,ck⟩ := p.corner
  have g : Grid Q e f e e e := by
    refine ⟨re,re,ident,k,k,ck,.inl rfl,ck.1,?_⟩
    apply link _ ck.2
    intro t rt
    exact ⟨fun g => False.elim (hf e ((p.vertical hf rt e re).mpr
      ((p.reverse t e (.inl re)).mpr g))),fun g => False.elim (hf _ g)⟩
  obtain ⟨_,_,_,_,height⟩ := p.projection _ _ _ _ g (fun h => p.unit h.1) re
  have eq := (height _ _ _ g g (.inl rfl)).trans
    (height _ _ _ g (p.axis hf re) (.inl rfl)).symm
  exact p.unit (eq.symm ▸ hf)

theorem nonzero (ck : Corner Q e f k) : ¬ Origin Q k := by
  intro hk
  have re : Radial Q e e := .inl rfl
  have gk : Grid Q e f e e k := ⟨re,re,ck.1,k,k,ck,.inl rfl,ck.1,ident⟩
  exact p.unit ((p.first (p.axis hk (zero_axis hk)) gk ident) ▸ hk)

theorem height (gx : Grid Q e f a b x) (gy : Grid Q e f c b y) : Same Q f x y := by
  obtain ⟨d,u,cd,ru,bu,xu⟩ := gx.2.2.2
  obtain ⟨k,v,ck,rv,bv,yv⟩ := gy.2.2.2
  have gu : Grid Q e f b b u := ⟨gx.2.1,gx.2.1,bu,d,u,cd,ru,bu,ident⟩
  have gv : Grid Q e f b b v := ⟨gy.2.1,gy.2.1,bv,k,v,ck,rv,bv,ident⟩
  exact link xu (link (fun t _ => (p.labels gu gv).1 t) (flip yv))

theorem image (ho : Origin Q o) (h : Dilation Q D) (da : D e a)
    (dv : D f v) : Grid Q e f o a v := by
  obtain ⟨k,ck⟩ := p.corner
  obtain ⟨w,dw⟩ := h.total k
  exact ⟨zero_axis ho,h.ray da,p.vertical ho (h.ray dv),k,w,ck,h.ray dw,
    h.compatible p.unit ck.1 da dw,h.compatible p.upright ck.2 dv dw⟩

theorem stands (m : Movements Q e) (ho : Origin Q o) (ra : Radial Q e a) :
    ∃ v, Grid Q e f o a v ∧ Radial Q f v := by
  obtain ⟨_,h,da⟩ := m.dilations a ra
  obtain ⟨v,dv⟩ := h.total f
  exact ⟨v,p.image ho h da dv,h.ray dv⟩

theorem test (m : Movements Q e) (ho : Origin Q o) (gx : Grid Q e f a b x)
    (gv : Grid Q e f o t v) : Q x v ↔ Q b t := by
  obtain ⟨_,gu,_⟩ := p.stands m ho gx.2.1
  obtain ⟨_,gw,rw⟩ := p.stands m ho gv.2.1
  exact ((p.labels gv gw).2 x).trans
    ((p.height gx gu _ rw).trans (p.calibration ho gu gw))

theorem second (m : Movements Q e) (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (g : Same Q f x y) : b=d := by
  obtain ⟨_,ho⟩ := p.origin
  apply p.unique ho gx.2.1 gy.2.1
  intro t rt
  obtain ⟨_,gv,rv⟩ := p.stands m ho rt
  exact (p.test m ho gx gv).symm.trans ((g _ rv).trans (p.test m ho gy gv))

theorem coords (m : Movements Q e) (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (g : SameRow Q x y) : a=c ∧ b=d :=
  ⟨p.first gx gy (fun t _ => g t),p.second m gx gy (fun t _ => g t)⟩

theorem vert_reverse (m : Movements Q e) (ho : Origin Q o)
    (gv : Grid Q e f o t v) (x : X) : Q x v ↔ Q v x := by
  obtain ⟨_,gw,rw⟩ := p.stands m ho gv.2.1
  exact ((p.labels gv gw).2 x).trans
    ((p.reverse _ _ (.inr rw)).trans ((p.labels gv gw).1 x).symm)

theorem swap (m : Movements Q e) (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (gu : Grid Q e f b a u) (gv : Grid Q e f d c v)
    (zero : Origin Q b ∨ Origin Q c ∨ Origin Q d) : Q x y → Q u v := by
  rcases zero with hb|hc|hd
  · obtain rfl := p.strip _ _ _ hb gx
    exact fun g => (p.vert_reverse m hb gu _).mp
      ((p.test m hb gv gu).mpr ((gy.2.2.1 _ gx.1).mpr ((p.reverse _ _ (.inl gx.1)).mpr g)))
  · obtain rfl := p.strip _ _ _ hc gv
    exact fun g => (gu.2.2.1 _ gv.1).mp ((p.test m hc gx gy).mp g)
  · obtain rfl := p.strip _ _ _ hd gy
    exact fun g => (p.test m hd gu gv).mpr ((gx.2.2.1 _ gy.1).mpr g)

end Incidence

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

/-! ## NativeSeedLinesSum -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Same Corner AddPoint Plus)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {T : X → X → X → Prop}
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

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

/-! ## NativeSeedLinesScale -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Times)
open PencilMoves (zero_axis)
variable {X : Type} {Q D : X → X → Prop}
variable {e f o a b c d j k x y z u v w t : X}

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

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

/-! ## NativeSeedLines -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Same Corner AddPoint)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {T : X → X → X → Prop}
variable {e f o a b c d j k x y z u v w t : X}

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

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

/-! ## NativeSeedReturn -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
variable {X : Type}
variable {x y z : X}
variable {K L : X → X → X → Prop}

def Agree (K L : X → X → X → Prop) := ∀ x y z, K x y z ↔ L x y z

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeShearBase -/
section
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e x y w a u : X}

def AlongColumn (Q : X → X → Prop) (e x y u : X) :=
  ∃ a w, ProjectiveScale Q e a y w ∧ IntrinsicSum Q x w u

end

/-! ## NativeHomogeneousBase -/
section
open NativeIncidencePlane (Grid)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f x y o a b c u v d : X}
variable {S : X → X → Prop}

structure ShearTest (Q : X → X → Prop) (e : X) (S : X → X → Prop) : Prop where
  left : ∀ {x y u}, AlongColumn Q e x y u → S x y → S u y
  right : ∀ {x y v}, AlongColumn Q e y x v → S x y → S x v
  flat : ∀ {x y}, S x x → S y y

def ShearPath (Q : X → X → Prop) (e x y u v : X) :=
  ∀ S, ShearTest Q e S → S x y → S u v

def PanelMove (Q : X → X → Prop) (e f o a b c d : X) :=
  ∃ x y u v, Grid Q e f a o x ∧ Grid Q e f o b y ∧ Grid Q e f c o u ∧ Grid Q e f o d v ∧
    ShearPath Q e x y u v

end

/-! ## NativeStateSymmetryAcross -/
section
open NativeIncidencePlane (Radial)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e x y w a b c r u v l : X}
variable {h : X}
variable {S : X → X → Prop}
variable {M : X → X → Prop}

def DistinctAxis (Q : X → X → Prop) (e : X) :=
  ∀ {x y}, Radial Q e x → SameRow Q y x → y=x

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}

def Across (G : X → Y → Prop) (S : X → X → Prop) (u v : Y) :=
  ∃ x y, G x u ∧ S x y ∧ G y v

section
variable (d : Bridge Q R G)
include d

theorem across_projections (source : ∀ x, ∃ y, M x y) (target : ∀ y, ∃ x, M x y) :
    (∀ u, ∃ v, Across G M u v) ∧ (∀ v, ∃ u, Across G M u v) := by
  constructor
  · intro u
    obtain ⟨x,xu⟩ := d.right u
    obtain ⟨y,xy⟩ := source x
    obtain ⟨v,yv⟩ := d.left y
    exact ⟨v,x,y,xu,xy,yv⟩
  · intro v
    obtain ⟨y,yv⟩ := d.right v
    obtain ⟨x,xy⟩ := target y
    obtain ⟨u,xu⟩ := d.left x
    exact ⟨u,x,y,xu,xy,yv⟩

theorem across_bridge (h : Bridge Q Q S) : Bridge R R (Across G S) := by
  obtain ⟨l,r⟩ := across_projections d h.left h.right
  refine ⟨l,r,?_⟩
  rintro _ _ _ _ ⟨_,_,a,b,c⟩ ⟨_,_,u,v,w⟩
  exact (d.edge a u).symm.trans ((h.edge b v).trans (d.edge c w))

end

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## IntrinsicRowsCarryBase -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e x : X}
variable {Y : Type} {G : X → Y → Prop} {R : Y → Y → Prop}
variable {a u v : Y}

theorem ir_carry_push_radial (s : DistinctAxis R a) (d : Bridge Q R G) (m : G e a) (dx : G x u)
    (r : Radial Q e x) : Radial R a u := by
  obtain ⟨_,v⟩ := d.ray m r
  exact (s v.2.2 (d.same_row dx v.1)).symm ▸ v.2.2

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeStateSymmetryRelation -/
section
open AreaLaw
variable {X : Type}
variable {x y : X}
variable {D : X → X → Prop}

def Covers (D : X → X → Prop) := (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y)

end

/-! ## NativeStateSymmetryTransport -/
section
open NativeIncidencePlane (Origin Same)
variable {X : Type} {Q P M D : X → X → Prop}
variable {k x y w u v l : X}

/-- Push a motion across a correspondence without choosing a point map. -/
def Transported (D M : X → X → Prop) (u v : X) :=
  ∃ x y, D x u ∧ M x y ∧ D y v

theorem transport_same (d : Bridge Q P D) (dk : D k l) (dx : D x u) (dy : D y v) :
    Same Q k x y ↔ Same P l u v :=
  ⟨d.same dk dx dy, d.flip.same dk dx dy⟩

theorem transport_total (d : Bridge Q P D) (m : ∀ x, ∃ y, M x y) (u : X) :
    ∃ v, Transported D M u v := by
  obtain ⟨x, dx⟩ := d.right u
  obtain ⟨y, my⟩ := m x
  obtain ⟨v, dy⟩ := d.left y
  exact ⟨v, x, y, dx, my, dy⟩

theorem transport_onto (d : Bridge Q P D) (m : ∀ y, ∃ x, M x y) (v : X) :
    ∃ u, Transported D M u v := by
  obtain ⟨y, dy⟩ := d.right v
  obtain ⟨x, mx⟩ := m y
  obtain ⟨u, dx⟩ := d.left x
  exact ⟨u, x, y, dx, mx, dy⟩

theorem transport_parallel (d : Bridge Q P D) (m : Generation.Parallel Q M) :
    Generation.Parallel P (Transported D M) := by
  refine ⟨transport_total d m.total, transport_onto d m.onto, ?_⟩
  rintro k _ _ _ _ nk ⟨_, _, dx, mx, du⟩ ⟨_, _, dy, my, dv⟩
  obtain ⟨w, dw⟩ := d.right k
  have nw : ¬ Origin Q w := fun h => nk ((d.origin dw).mp h)
  exact (transport_same d dw dx dy).symm.trans
    ((m.compare nw mx my).trans (transport_same d dw du dv))

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## NativeGenerationFrameAxis -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same Corner Grid)
open PencilMoves (zero_axis)
variable {X : Type} {Q S : X → X → Prop} {e f o a b x y k : X}

def FlipAxes (Q : X → X → Prop) (e f : X) :=
  ∃ S, Bridge Q Q S ∧ S e f ∧
    ∀ {k x}, Corner Q e f k → Radial Q k x → S x x

structure Frame (Q : X → X → Prop) (e f : X) : Prop where
  origin : ∃ o, Origin Q o
  perpendicular : ∃ x, ¬ Origin Q x ∧ ∀ t, Radial Q e t → ¬ Q x t
  projection : Projection Q e f
  cover : ∀ x, ∃ a b, Grid Q e f a b x
  detect : ∀ {x}, (∀ t, Radial Q e t ∨ Radial Q f t → ¬ Q x t) → Origin Q x
  axis : ∀ {a x}, Radial Q e a → SameRow Q x a → x=a
  reverse : ∀ {a x}, Radial Q e a → Q a x → Q x a
  swap : FlipAxes Q e f

namespace Frame
variable (h : Frame Q e f)
include h

theorem unit : ¬ Origin Q e := by
  obtain ⟨_,n,g⟩ := h.perpendicular
  exact fun ho => n (fun t => g t (.inr fun ⟨_,l,_⟩ => ho _ l))

theorem upright : ¬ Origin Q f := by
  obtain ⟨_,d,s,_⟩ := h.swap
  exact fun u => h.unit ((d.origin s).mpr u)

theorem corner : ∃ k, Corner Q e f k := by
  obtain ⟨_,_,_,_,_,k,_,c,_⟩ := h.cover e
  exact ⟨k,c⟩

theorem right_zero (ho : Origin Q o) (x : X) : ¬ Q x o := by
  obtain ⟨_,_,g⟩ := h.cover x
  exact fun u => ho _ (h.reverse g.1 ((g.2.2.1 _ (zero_axis ho)).mpr u))

theorem rank (m : Movements Q e) (hx : Same Q e x y) (hy : Same Q f x y) :
    SameRow Q x y := by
  obtain ⟨_,ho⟩ := h.origin
  obtain ⟨_,s⟩ := m.shifts
  obtain ⟨d,u⟩ := s.onto x y
  have hd : Origin Q d := by
    apply h.detect
    intro t ht g
    rcases ht with r|r
    · exact ho _ ((s.back h.unit (s.zero ho x).2 u hx t r).mpr g)
    · exact ho _ ((s.back h.upright (s.zero ho x).2 u hy t r).mpr g)
  intro k
  have step (n : ¬ Origin Q k) : Q x k ↔ Q y k :=
    s.compatible n ident (fun t _ => ⟨fun g => (ho t g).elim,fun g => (hd t g).elim⟩)
      (s.zero ho x).2 u k (.inl rfl)
  exact ⟨fun g => (step fun a => h.right_zero a _ g).mp g,
    fun g => (step fun a => h.right_zero a _ g).mpr g⟩

theorem bottom (ho : Origin Q o) : Grid Q e f o o o := by
  obtain ⟨_,c⟩ := h.corner
  exact ⟨zero_axis ho,zero_axis ho,ident,_,_,c,zero_axis ho,ident,ident⟩

theorem vanish (ho : Origin Q o) (g : Grid Q e f o o x) : Origin Q x := by
  obtain ⟨_,d,s,fix⟩ := h.swap
  obtain ⟨_,u⟩ := d.left o
  have hu := (d.origin u).mp ho
  obtain ⟨_,_,c,r,a,b⟩ := g.2.2.2
  have high := link (d.same s u (fix c r) a) (flip b)
  apply h.detect
  intro t ht j
  exact ht.elim (fun v => ho _ ((g.2.2.1 t v).mpr j)) (fun v => hu _ ((high t v).mpr j))

theorem first_zero (ho : Origin Q o) (sx : Same Q e o x) : ∃ b, Grid Q e f o b x := by
  obtain ⟨_,_,g⟩ := h.cover x
  exact ⟨_,zero_axis ho,g.2.1,sx,g.2.2.2⟩

theorem cross (ho : Origin Q o) (g : Grid Q e f o b x) (ny : ¬ Origin Q x)
    (a0 : Grid Q e f a k y) (r : Radial Q x y) : Origin Q a := by
  intro t hit
  obtain ⟨_,_,_,_,unique⟩ := h.projection _ _ _ _ a0 (fun h => h.1 _ hit) (zero_axis ho)
  have eq := (unique _ _ _ a0 g r).trans
    (unique _ _ _ a0 (h.bottom ho) (swap_radial (zero_axis ho))).symm
  exact ny (h.vanish ho (eq ▸ g))

theorem along (ho : Origin Q o) (nx : ¬ Origin Q x) (s : Same Q e o x)
    (r : Radial Q x y) : Same Q e o y := by
  obtain ⟨_,gx⟩ := h.first_zero ho s
  obtain ⟨_,_,gy⟩ := h.cover y
  have zero := h.cross ho gx nx gy r
  exact fun t rt => ⟨fun j => (ho _ j).elim,
    fun j => (zero _ ((gy.2.2.1 t rt).mpr j)).elim⟩

theorem at_second (ho : Origin Q o) : Same Q e o f := by
  obtain ⟨x,n,k⟩ := h.perpendicular
  have s : Same Q e o x := fun t r => ⟨fun j => (ho _ j).elim,fun j => (k t r j).elim⟩
  obtain ⟨_,g⟩ := h.first_zero ho s
  intro t r
  refine ⟨fun j => (ho _ j).elim,?_⟩
  intro j
  have away : ¬ Radial Q f x :=
    fun u => ho _ ((h.along ho n s (swap_radial u) t r).mpr j)
  obtain ⟨_,_,_,_,unique⟩ := h.projection _ _ _ _ g (fun h => away h.2) (zero_axis ho)
  have eq := (unique _ _ _ g g (.inl rfl)).trans
    (unique _ _ _ g (h.bottom ho) (swap_radial (zero_axis ho))).symm
  exact (n (h.vanish ho (eq ▸ g))).elim

theorem normal : Normal Q e f := by
  obtain ⟨_,ho⟩ := h.origin
  exact fun _ r u => ho _ ((h.at_second ho _ r).mpr (h.reverse r u))

theorem vertical (ho : Origin Q o) (r : Radial Q f x) : Same Q e o x :=
  h.along ho h.upright (h.at_second ho) r

theorem low (ho : Origin Q o) (r : Radial Q e x) : Same Q f o x :=
  fun _ v => ⟨fun j => (ho _ j).elim,
    fun j => (ho _ ((h.vertical ho v _ r).mpr (h.reverse r j))).elim⟩

theorem on_axis (ho : Origin Q o) (r : Radial Q e x) : Grid Q e f x o x := by
  obtain ⟨_,c⟩ := h.corner
  exact ⟨r,zero_axis ho,ident,_,_,c,zero_axis ho,ident,flip (h.low ho r)⟩

end Frame

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation

/-! ## NativeGenerationDilationAxis -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {T : X → X → X → Prop}
variable {e f o a x y z u k : X}

structure ShiftFrame (Q : X → X → Prop) (e f : X) : Prop extends Frame Q e f where
  shifts : ∃ T, Reversible Q T

namespace ShiftFrame
variable (h : ShiftFrame Q e f)
include h

theorem separate : Separates Q e f := by
  intro x y hx hy
  obtain ⟨_,ho⟩ := h.origin
  obtain ⟨_,s⟩ := h.shifts
  obtain ⟨d,u⟩ := s.onto x y
  have hd : Origin Q d := by
    apply h.detect
    intro t ht g
    rcases ht with r|r
    · exact ho _ ((s.back h.unit (s.zero ho x).2 u hx t r).mpr g)
    · exact ho _ ((s.back h.upright (s.zero ho x).2 u hy t r).mpr g)
  intro k
  have step (n : ¬ Origin Q k) : Q x k ↔ Q y k :=
    s.compatible n ident (fun t _ => ⟨fun g => (ho t g).elim,fun g => (hd t g).elim⟩)
      (s.zero ho x).2 u k (.inl rfl)
  exact ⟨fun g => (step fun a => h.right_zero a _ g).mp g,
    fun g => (step fun a => h.right_zero a _ g).mpr g⟩

theorem first_line (ho : Origin Q o) (low : Same Q f o x) : Radial Q e x := by
  obtain ⟨_,_,g⟩ := h.cover x
  have eq := h.axis g.1 (h.separate (flip g.2.2.1) (link (flip low) (h.low ho g.1)))
  exact eq.symm ▸ g.1

theorem axis_unique (rx : Radial Q e x) (ry : Radial Q e y) (s : Same Q e x y) :
    x=y := by
  obtain ⟨_,ho⟩ := h.origin
  exact h.axis ry (h.separate s (link (flip (h.low ho rx)) (h.low ho ry)))

theorem at_unit (rx : Radial Q e x) (ry : Radial Q e y) :
    ∃ z, Radial Q e z ∧ ∀ k, ¬ Origin Q k → (Same Q k x y ↔ Same Q k e z) := by
  obtain ⟨_,ho⟩ := h.origin
  obtain ⟨_,s⟩ := h.shifts
  obtain ⟨d,xy⟩ := s.onto x y
  obtain ⟨z,ez⟩ := s.total e d
  have same (k : X) (nk : ¬ Origin Q k) : Same Q k x y ↔ Same Q k e z :=
    ⟨fun g => s.compatible nk ident (s.back nk (s.zero ho x).2 xy g) (s.zero ho e).2 ez,
     fun g => s.compatible nk ident (s.back nk (s.zero ho e).2 ez g) (s.zero ho x).2 xy⟩
  have low := (same f h.upright).mp (link (flip (h.low ho rx)) (h.low ho ry))
  exact ⟨z,h.first_line ho (link (h.low ho (.inl rfl)) low),same⟩

theorem decide_axis (rx : Radial Q e x) (ry : Radial Q e y) : x=y ∨ x≠y := by
  obtain ⟨z,rz,compare⟩ := h.at_unit rx ry
  rcases id rz with eq|no
  · subst z
    exact .inl (h.axis_unique rx ry ((compare e h.unit).mpr ident))
  · right
    rintro rfl
    have eq := h.axis_unique (.inl rfl) rz ((compare e h.unit).mp ident)
    exact h.unit fun _ hit => no ⟨_,hit,eq ▸ hit⟩

theorem zero_or (rx : Radial Q e x) : Origin Q x ∨ ¬ Origin Q x := by
  obtain ⟨_,ho⟩ := h.origin
  rcases h.decide_axis rx (zero_axis ho) with eq|ne
  · exact .inl (eq.symm ▸ ho)
  · exact .inr fun u => ne (h.axis (zero_axis ho)
      (fun t => ⟨fun j => (u t j).elim,fun j => (ho t j).elim⟩))

theorem stays (rx : Radial Q e x) (nx : ¬ Origin Q x) (r : Radial Q x y) :
    Radial Q e y := by
  obtain ⟨_,d,s,_⟩ := h.swap
  obtain ⟨o,ho⟩ := h.origin
  obtain ⟨_,so⟩ := d.left o
  obtain ⟨_,sx⟩ := d.right x
  obtain ⟨_,sy,_,ry⟩ := d.flip.ray sx r
  have hu := (d.origin so).mp ho
  have low := d.flip.same s so sx (h.low hu rx)
  have along := h.along ho (fun hz => nx ((d.origin sx).mp hz)) low ry
  exact h.first_line hu (d.same s so sy along)

theorem reaches (sw : Sweep Q e) : Direction.Transitive Q e := by
  intro x
  obtain ⟨a,_,g⟩ := h.cover x
  rcases h.zero_or g.1 with ho|ne
  · obtain ⟨_,d,s,_⟩ := h.swap
    obtain ⟨_,so⟩ := d.left a
    obtain ⟨_,sx⟩ := d.left x
    exact ⟨_,_,d,sx,h.first_line ((d.origin so).mp ho) (d.same s so sx g.2.2.1)⟩
  · obtain ⟨y,_,gy,r,_⟩ := h.projection _ _ _ _ g (fun h => ne h.1) (.inl rfl)
    have ny : ¬ Origin Q y := fun hz =>
      h.unit (h.axis (.inl rfl) (h.separate (flip gy.2.2.1) (h.low hz (.inl rfl))) ▸ hz)
    obtain ⟨_,_,d,sy,ry⟩ := sw y gy.2.2.1
    obtain ⟨_,sx,_,rx⟩ := d.ray sy r
    exact ⟨_,_,d,sx,h.stays ry (fun hz => ny ((d.origin sy).mpr hz)) rx⟩

end ShiftFrame

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation

/-! ## NativeGenerationDilationRay -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop} {e f x y z k a b u : X}

namespace ShiftFrame
variable (h : ShiftFrame Q e f)
include h

theorem unit_neighbor (rx : Radial Q e x) (ry : Radial Q e y)
    (hx : Q e x) (hy : Q e y) : x=y := by
  have compare {w t : X} (rw : Radial Q e w) (q : Q e w) (rt : Radial Q e t) :
      Q w t ↔ t=e :=
    ⟨fun g => (rt.resolve_right fun bad => bad ⟨w,q,h.reverse rw g⟩).symm,
      fun eq => eq.symm ▸ h.reverse (.inl rfl) q⟩
  exact h.axis_unique rx ry (fun _ rt => (compare rx hx rt).trans (compare ry hy rt).symm)

theorem first_probe (rx : Radial Q e x) (ry : Radial Q e y) (hy : Q e y) : Radial Q x y := by
  rcases h.decide_axis rx ry with eq|ne
  · exact .inl eq
  right
  rintro ⟨w,wx,wy⟩
  obtain ⟨u,_,g⟩ := h.cover w
  have ux := (g.2.2.1 _ rx).mpr (h.reverse rx wx)
  have uy := (g.2.2.1 _ ry).mpr (h.reverse ry wy)
  have eq := g.1.resolve_right fun no => no ⟨y,hy,uy⟩
  exact ne (h.unit_neighbor rx ry (eq.symm ▸ ux) hy)

theorem detect_unit (rk : Radial Q e k) (rx : Radial Q e x)
    (agree : Same Q k e x) : e=x := by
  apply rx.resolve_right
  intro apart
  obtain ⟨_,ho⟩ := h.origin
  apply h.unit
  apply h.detect
  intro t ht edge
  rcases ht with r|r
  · exact apart ⟨t,edge,(agree t (h.first_probe rk r edge)).mp edge⟩
  · exact ho _ ((h.low ho (.inl rfl) _ r).mpr edge)

theorem detect_axis (rk : Radial Q e k) (nk : ¬ Origin Q k)
    (rx : Radial Q e x) (ry : Radial Q e y) (agree : Same Q k x y) : x=y := by
  obtain ⟨z,rz,cmp⟩ := h.at_unit rx ry
  have eq := h.detect_unit rk rz ((cmp k nk).mp agree)
  subst z
  exact h.axis_unique rx ry ((cmp e h.unit).mpr ident)

theorem chord (rx : Radial Q e x) (ry : Radial Q e y) (q : Q x k) (r : Q y k) : Same Q k x y := by
  intro t rt
  have eq {w : X} (rw : Radial Q e w) (a : Q w k) (b : Q w t) : k=t :=
    rt.resolve_right fun no => no ⟨w,h.reverse rw a,h.reverse rw b⟩
  exact ⟨fun g => eq rx q g ▸ r,fun g => eq ry r g ▸ q⟩

theorem axis_chain (rx : Radial Q e x) (ry : Radial Q e y) : Radial Q x y := by
  rcases h.decide_axis rx ry with eq|ne
  · exact .inl eq
  right
  rintro ⟨w,wx,wy⟩
  obtain ⟨u,_,g⟩ := h.cover w
  have ux := (g.2.2.1 _ rx).mpr (h.reverse rx wx)
  have uy := (g.2.2.1 _ ry).mpr (h.reverse ry wy)
  exact ne (h.detect_axis g.1 (fun bad => bad _ ux) rx ry
    (h.chord rx ry (h.reverse g.1 ux) (h.reverse g.1 uy)))

end ShiftFrame

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation

/-! ## NativeGenerationDilationColumn -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M S : X → X → Prop} {e f x y z k l a b u v o : X}

structure ColumnMap (Q : X → X → Prop) (e f : X) (M : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, M x y
  fixed : ∃ o, Origin Q o ∧ M o o
  preserve : ∀ {k x y u v}, k=f ∨ Same Q e e k → Same Q k x y → M x u → M y v → Same Q k u v

def ColumnMaps (Q : X → X → Prop) (e f : X) :=
  ∀ a, Radial Q e a → ¬ Origin Q a → ∃ M, ColumnMap Q e f M ∧ M e a

def ParallelOrbit (Q : X → X → Prop) (e : X) :=
  ∀ a, Radial Q e a → ¬ Origin Q a → ∃ M o, Parallel Q M ∧ Origin Q o ∧ M o o ∧ M e a

namespace ShiftFrame
variable (h : ShiftFrame Q e f)
include h

theorem column_nonzero (g : Same Q e e k) : ¬ Origin Q k := by
  intro hz
  exact h.unit (h.axis (.inl rfl) (h.separate (flip g) (h.low hz (.inl rfl))) ▸ hz)

theorem probe_line (ra : Radial Q e a) (rb : Radial Q e b) (nb : ¬ Origin Q b)
    (s : Same Q a x y) : Same Q b x y :=
  fun _ rt => s _ (h.axis_chain ra (h.stays rb nb rt))

theorem change_probe (d : Bridge Q Q S) (sk : S k a) (sl : S l b)
    (ra : Radial Q e a) (rb : Radial Q e b) (nl : ¬ Origin Q l)
    (s : Same Q k x y) : Same Q l x y := by
  obtain ⟨_,sx⟩ := d.left x
  obtain ⟨_,sy⟩ := d.left y
  have nb : ¬ Origin Q b := fun hz => nl ((d.origin sl).mpr hz)
  exact d.flip.same sl sx sy (h.probe_line ra rb nb (d.same sk sx sy s))

theorem probe_reduction (sw : Sweep Q e) (nk : ¬ Origin Q k) :
    ∃ l, (l=f ∨ Same Q e e l) ∧ ∀ x y, Same Q k x y ↔ Same Q l x y := by
  obtain ⟨a,_,g⟩ := h.cover k
  rcases h.zero_or g.1 with ho|ne
  · obtain ⟨_,d,s,_⟩ := h.swap
    obtain ⟨_,so⟩ := d.left a
    obtain ⟨_,sk⟩ := d.left k
    obtain ⟨_,sf⟩ := d.left f
    have hz := (d.origin so).mp ho
    have rk := h.first_line hz (d.same s so sk g.2.2.1)
    have rf := h.first_line hz (d.same s so sf (h.at_second ho))
    exact ⟨f,.inl rfl,fun _ _ => ⟨h.change_probe d sk sf rk rf h.upright,
      h.change_probe d sf sk rf rk nk⟩⟩
  · obtain ⟨l,_,gl,rl,_⟩ := h.projection _ _ _ _ g (fun h => ne h.1) (.inl rfl)
    obtain ⟨_,_,d,sl,r⟩ := sw l gl.2.2.1
    obtain ⟨_,sk,_,rv⟩ := d.ray sl rl
    have nl := h.column_nonzero gl.2.2.1
    have rk := h.stays r (fun hz => nl ((d.origin sl).mpr hz)) rv
    exact ⟨l,.inr gl.2.2.1,fun _ _ => ⟨h.change_probe d sk sl rk r nl,
      h.change_probe d sl sk r rk nk⟩⟩

theorem compare (sw : Sweep Q e) (m : ColumnMap Q e f M) (nk : ¬ Origin Q k)
    (s : Same Q k x y) (mx : M x u) (my : M y v) : Same Q k u v := by
  obtain ⟨_,col,g⟩ := h.probe_reduction sw nk
  exact (g _ _).mpr (m.preserve col ((g _ _).mp s) mx my)

theorem radial_image (sw : Sweep Q e) (m : ColumnMap Q e f M) (mx : M x y) :
    ∃ z, Radial Q x z ∧ SameRow Q y z := by
  obtain ⟨o,ho,mo⟩ := m.fixed
  obtain ⟨_,a,d,sx,ra⟩ := h.reaches sw x
  obtain ⟨b,sy⟩ := d.left y
  obtain ⟨_,so⟩ := d.left o
  obtain ⟨_,sk⟩ := d.right f
  have nk := fun g => h.upright ((d.origin sk).mp g)
  have hz := (d.origin so).mp ho
  have s := d.flip.same sk so sx (h.low hz ra)
  have rb := h.first_line hz (d.same sk so sy (h.compare sw m nk s mo mx))
  rcases h.axis_chain ra rb with eq|no
  · subst b
    exact ⟨x,.inl rfl,d.flip.same_row sy sx⟩
  · refine ⟨y,.inr ?_,fun _ => Iff.rfl⟩
    rintro ⟨w,u,v⟩
    obtain ⟨_,t⟩ := d.left w
    exact no ⟨_,(d.edge sx t).mp u,(d.edge sy t).mp v⟩

theorem dilation (sw : Sweep Q e) (m : ColumnMap Q e f M) :
    Dilation Q (fun x z => Radial Q x z ∧ ∃ y, M x y ∧ SameRow Q y z) := by
  refine ⟨?_,fun g => g.1,?_⟩
  · intro x
    obtain ⟨_,my⟩ := m.total x
    obtain ⟨_,r,s⟩ := h.radial_image sw m my
    exact ⟨_,r,_,my,s⟩
  · rintro k x y u v nk s ⟨_,_,mx,sx⟩ ⟨_,_,my,sy⟩ t rt
    exact (sx t).symm.trans ((h.compare sw m nk s mx my t rt).trans (sy t))

theorem movements_of_column (sw : Sweep Q e) (g : ColumnMaps Q e f) : Movements Q e := by
  refine ⟨h.shifts,?_⟩
  intro a r
  rcases h.zero_or r with ho|ne
  · refine ⟨fun _ x => x=a,⟨fun _ => ⟨_,rfl⟩,?_,?_⟩,rfl⟩
    · rintro _ _ rfl
      exact PencilMoves.zero_axis ho
    · rintro _ _ _ _ _ _ _ rfl rfl
      exact ident
  · obtain ⟨_,m,u⟩ := g a r ne
    exact ⟨_,h.dilation sw m,r,_,u,fun _ => Iff.rfl⟩

theorem columns_of_parallel (g : ParallelOrbit Q e) : ColumnMaps Q e f := by
  intro a r n
  obtain ⟨_,_,m,ho,fixed,u⟩ := g _ r n
  refine ⟨_,⟨m.total,⟨_,ho,fixed⟩,?_⟩,u⟩
  intro k x y u v c s l w
  have nk := c.elim (fun eq => eq.symm ▸ h.upright) h.column_nonzero
  exact (m.compare nk l w).mp s

end ShiftFrame

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial)
open AreaLaw

/-! ## NativePencilOrbitBase -/
section
open NativeIncidencePlane (Same Corner)
variable {X : Type} {Q : X → X → Prop}
variable {e f k x y o a : X}
variable {S : X → X → Prop}
variable {M : X → X → Prop}

def CenterSlides (Q : X → X → Prop) (e f o : X) :=
  ∀ x, ∃ M y, Slide Q f M ∧ M x y ∧ Same Q e o y

def ExchangeAxes (Q : X → X → Prop) (e f : X) :=
  ∃ S, Bridge Q Q S ∧ S e f ∧ S f e ∧
    ∀ {k x}, Corner Q e f k → Radial Q k x → S x x

structure Spine (Q : X → X → Prop) (e f o : X) : Prop where
  origin : Origin Q o
  pin : ∀ {x}, Origin Q x → x=o
  unit : ¬ Origin Q e
  low : ∀ x, Radial Q e x ↔ Same Q f o x
  pencil : ∀ {a}, Radial Q e a → ¬ Origin Q a → ∀ x, Radial Q a x ↔ Radial Q e x
  reverse : ∀ {a x}, Radial Q e a → Q a x → Q x a
  exchange : ExchangeAxes Q e f
  orbits : Homogeneous Q e
  center : CenterSlides Q e f o
  scale : ParallelOrbit Q e

end

/-! ## NativePencilOrbitAxis -/
section
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g x y o a r s t u v l : X}
variable {n h : X}
variable {M : X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem Spine.upright : ¬ Origin Q f := by
  obtain ⟨_,g,u,_⟩ := p.exchange
  exact fun hz => p.unit ((g.origin u).mpr hz)

theorem Spine.change (ra : Radial Q e a) (na : ¬ Origin Q a) (x y : X) :
    Same Q a x y ↔ Same Q e x y :=
  ⟨fun h t r => h t ((p.pencil ra na t).mpr r),fun h t r => h t ((p.pencil ra na t).mp r)⟩

theorem Spine.read (x : X) : ∃ a, Radial Q e a ∧ Same Q e a x := by
  obtain ⟨_,_,m,mx,u⟩ := p.center x
  obtain ⟨_,mo⟩ := m.onto o
  exact ⟨_,(p.low _).mpr (flip (m.along mo)),(m.compare p.unit mo mx).mpr u⟩

theorem Spine.live : ¬ Same Q e o e := by
  intro silent
  apply p.unit
  intro y hit
  obtain ⟨a,ra,u⟩ := p.read y
  have ae := (u e (.inl rfl)).mpr (p.reverse (.inl rfl) hit)
  exact p.origin a ((silent a ra).mpr (p.reverse ra ae))

theorem Spine.silent (ra : Radial Q e a) (s : Same Q e o a) : a=o := by
  apply p.pin
  intro t hit
  obtain ⟨_,_,m,hz,mo,ma⟩ := p.scale a ra (fun u => u t hit)
  obtain rfl := p.pin hz
  exact p.live ((m.compare p.unit mo ma).mpr s)

theorem Spine.axis_slide (ra : Radial Q e a) : ∃ M, Slide Q f M ∧ M o a := by
  obtain ⟨M,y,m,u,v⟩ := p.center a
  have ry := (p.low y).mpr (link ((p.low a).mp ra) (m.along u))
  obtain rfl := p.silent ry v
  exact ⟨Reverse M,⟨⟨m.onto,m.total,fun n l r => (m.compare n l r).symm⟩,
    fun g => flip (m.along g)⟩,u⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

/-! ## NativePencilOrbitLocal -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop} {e f o a z : X}

def PencilOrbit (Q : X → X → Prop) (e o : X) :=
  ∀ x, Same Q e o x ∨
    ∃ M z, Generation.Parallel Q M ∧ M o o ∧ M e z ∧ Same Q e z x

structure LocalSpine (Q : X → X → Prop) (e f o : X) : Prop where
  origin : Origin Q o
  pin : ∀ {x}, Origin Q x → x=o
  unit : ¬ Origin Q e
  low : ∀ x, Radial Q e x ↔ Same Q f o x
  pencil : ∀ {a}, Radial Q e a → ¬ Origin Q a → ∀ x, Radial Q a x ↔ Radial Q e x
  reverse : ∀ {a x}, Radial Q e a → Q a x → Q x a
  exchange : ExchangeAxes Q e f
  orbits : Homogeneous Q e
  slide : ∃ M, Slide Q f M ∧ M o e
  orbit : PencilOrbit Q e o

namespace LocalSpine
variable (p : LocalSpine Q e f o)
include p

theorem upright : ¬ Origin Q f := by
  obtain ⟨_,d,ef,_⟩ := p.exchange
  exact fun zero => p.unit ((d.origin ef).mpr zero)

theorem image (m : Generation.Parallel Q M) (mo : M o o) (mz : M e z) : Radial Q e z :=
  (p.low z).mpr ((m.compare p.upright mo mz).mp ((p.low e).mp (.inl rfl)))

theorem read (x : X) : ∃ a, Radial Q e a ∧ Same Q e a x := by
  rcases p.orbit x with silent|⟨_,_,m,mo,mz,same⟩
  · exact ⟨o,PencilMoves.zero_axis p.origin,silent⟩
  · exact ⟨_,p.image m mo mz,same⟩

theorem live (ra : Radial Q e a) (na : ¬ Origin Q a) : ¬ Same Q e o a := by
  intro silent
  apply na
  intro x hit
  obtain ⟨b,rb,bx⟩ := p.read x
  have ba := (bx a ra).mpr (p.reverse ra hit)
  exact p.origin b ((silent b rb).mpr (p.reverse rb ba))

theorem unique (ra : Radial Q e a) (na : ¬ Origin Q a) (rz : Radial Q e z)
    (same : Same Q e z a) : z=a := by
  rcases (p.pencil ra na z).mpr rz with eq|apart
  · exact eq.symm
  · exact False.elim (p.live ra na (fun t rt =>
      ⟨fun h => (p.origin t h).elim,fun h => (apart ⟨t,h,(same t rt).mpr h⟩).elim⟩))

theorem scale : ParallelOrbit Q e := by
  intro a ra na
  obtain ⟨M,z,m,mo,mz,same⟩ := (p.orbit a).resolve_left (p.live ra na)
  exact ⟨M,o,m,p.origin,mo,p.unique ra na (p.image m mo mz) same ▸ mz⟩

theorem to_image (m : Generation.Parallel Q M) (mo : M o o) (mz : M e z) :
    ∃ N, Slide Q f N ∧ N o z := by
  obtain ⟨D,d,de⟩ := p.slide
  have inv : Generation.Parallel Q (Reverse M) :=
    ⟨m.onto,m.total,fun n l r => (m.compare n l r).symm⟩
  exact ⟨Via (Reverse M) D,via_motion inv p.upright d,o,e,mo,de,mz⟩

theorem center : CenterSlides Q e f o := by
  intro x
  rcases p.orbit x with silent|⟨_,z,m,mo,mz,same⟩
  · have stay : Slide Q f Eq := by
      refine ⟨⟨fun a => ⟨a,rfl⟩,fun a => ⟨a,rfl⟩,?_⟩,?_⟩
      · rintro _ _ _ _ _ _ rfl rfl
        exact Iff.rfl
      · rintro _ _ rfl
        exact ident
    exact ⟨Eq,x,stay,rfl,silent⟩
  · obtain ⟨N,n,oz⟩ := p.to_image m mo mz
    obtain ⟨y,yx⟩ := n.onto x
    exact ⟨Reverse N,y,⟨⟨n.onto,n.total,fun h l r => (n.compare h l r).symm⟩,
      fun g => flip (n.along g)⟩,yx,(n.compare p.unit oz yx).mpr same⟩

theorem spine : Spine Q e f o :=
  ⟨p.origin,p.pin,p.unit,p.low,p.pencil,p.reverse,p.exchange,p.orbits,p.center,p.scale⟩

end LocalSpine

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

/-! ## NativePencilOrbitMotion -/
section
open Generation (Slide)
open NativeIncidencePlane (Origin Same)
variable {X : Type} {Q D : X → X → Prop} {e f o k y : X}
variable (p : Spine Q e f o)
include p

theorem Spine.bridge_pin (d : Bridge Q Q D) : D o o := by
  obtain ⟨_,a⟩ := d.left o
  exact p.pin ((d.origin a).mp p.origin) ▸ a

theorem Spine.move (x : X) : ∃ M, Generation.Parallel Q M ∧ M x o := by
  obtain ⟨D,a,d,xa,ra⟩ := p.orbits.transitive x
  obtain ⟨M,m,oa⟩ := p.axis_slide ra
  have v := via_bridge d m.toParallel
  exact ⟨Reverse (Via D M),⟨v.onto,v.total,fun n l r => (v.compare n l r).symm⟩,
    o,a,p.bridge_pin d,oa,xa⟩

theorem Spine.first_slide (h : Same Q e o y) : ∃ M, Slide Q e M ∧ M o y := by
  obtain ⟨D,d,ef,_⟩ := p.exchange
  obtain ⟨a,ya⟩ := d.left y
  have oo := p.bridge_pin d
  obtain ⟨M,m,oa⟩ := p.axis_slide ((p.low a).mpr (d.same ef oo ya h))
  exact ⟨Via D M,via_slide d ef m,o,a,oo,oa,ya⟩

theorem Spine.origin_slide (nk : ¬ Origin Q k) (h : Same Q k o y) :
    ∃ M, Slide Q k M ∧ M o y := by
  obtain ⟨D,a,d,ka,ra⟩ := p.orbits.transitive k
  have na : ¬ Origin Q a := fun hz => nk ((d.origin ka).mpr hz)
  have oo := p.bridge_pin d
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨M,m,ob⟩ := p.first_slide ((p.change ra na o b).mp (d.same ka oo yb h))
  have along : Slide Q a M := ⟨m.toParallel,fun g => (p.change ra na _ _).mpr (m.along g)⟩
  exact ⟨Via D M,via_slide d ka along,o,b,oo,ob,yb⟩

theorem Spine.slides : Generation.Slides Q := by
  intro k nk x y h
  obtain ⟨D,d,xo⟩ := p.move x
  obtain ⟨b,yb⟩ := d.total y
  obtain ⟨M,m,ob⟩ := p.origin_slide nk ((d.compare nk xo yb).mp h)
  exact ⟨Via D M,via_motion d nk m,o,b,xo,ob,yb⟩

end

/-! ## NativePencilOrbitAxes -/
section
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open PencilMoves (zero_axis)
open NativeIncidencePlane (Same Corner)
variable {X : Type} {Q : X → X → Prop}
variable {e f g j k x y z o a b d r s t u v l : X}
variable {n h : X}
variable (p : Spine Q e f o)
include p

theorem Spine.crossing : Crossing Q e f := by
  intro x y
  obtain ⟨_,_,g,gx,u⟩ := p.center x
  obtain ⟨j,gy⟩ := g.total y
  obtain ⟨_,l,m,mv,v⟩ := p.center j
  obtain ⟨_,t⟩ := g.onto l
  exact ⟨_,(g.compare p.unit gx t).mpr (link (flip u) v),link (g.along t)
    (link (flip (m.along mv)) (flip (g.along gy)))⟩

theorem Spine.separate : Generation.Separates Q e f := by
  intro x y a b
  obtain ⟨_,m,h⟩ := p.move x
  obtain ⟨z,g⟩ := m.total y
  have eq := p.silent ((p.low _).mpr ((m.compare p.upright h g).mp b))
    ((m.compare p.unit h g).mp a)
  obtain rfl := eq
  intro k
  have ok (n : ¬ Origin Q k) := (m.compare n h g).mpr ident k (.inl rfl)
  have right (z : X) (hit : Q z k) : ¬ Origin Q k := by
    intro hz
    obtain ⟨_,ra,u⟩ := p.read z
    exact hz _ (p.reverse ra ((u _ (zero_axis hz)).mpr hit))
  exact ⟨fun l => (ok (right _ l)).mp l,fun l => (ok (right _ l)).mpr l⟩

theorem Spine.corner : ∃ k, Corner Q e f k := by
  obtain ⟨_,l,r⟩ := p.crossing e f
  exact ⟨_,l,flip r⟩

theorem Spine.aligned_axis (x : X) : Aligned Q e x ↔ Radial Q e x := by
  constructor
  · rintro ⟨_,r,s⟩
    exact (p.low _).mpr (link ((p.low _).mp r) (fun t _ => s t))
  · exact fun r => ⟨_,r,fun _ => Iff.rfl⟩

theorem Spine.vertical (x : X) : Same Q e o x ↔ Aligned Q f x := by
  obtain ⟨_,d,ef,fe,_⟩ := p.exchange
  have oo := p.bridge_pin d
  constructor
  · intro u
    obtain ⟨a,ax⟩ := d.right x
    obtain ⟨_,az,_,rz⟩ := d.ray ef ((p.low a).mpr (d.flip.same fe oo ax u))
    exact ⟨_,rz,d.same_row az ax⟩
  · rintro ⟨_,r,s⟩
    obtain ⟨_,uz,_,ru⟩ := d.flip.ray ef r
    exact link (d.same fe oo uz ((p.low _).mp ru)) (fun t _ => s t)

theorem Spine.high : Same Q e o f := (p.vertical f).mpr ⟨f,.inl rfl,fun _ => Iff.rfl⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

/-! ## NativePencilOrbitFourCore -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q D : X → X → Prop} {e f o k l x y u v z : X}

namespace Spine
variable (p : Spine Q e f o)
include p

theorem aligned_probe (nk : ¬ Origin Q k) (nl : ¬ Origin Q l) (a : Aligned Q k l)
    (x y : X) : Same Q k x y ↔ Same Q l x y := by
  obtain ⟨_,u,d,ku,ru⟩ := p.orbits.transitive k
  obtain ⟨v,lv⟩ := d.left l
  obtain ⟨_,dx⟩ := d.left x
  obtain ⟨_,dy⟩ := d.left y
  have nu := fun h => nk ((d.origin ku).mpr h)
  obtain ⟨_,r,w⟩ := four_aligned d ku lv a
  have rv := (p.low v).mpr (link ((p.low _).mp ((p.pencil ru nu _).mp r)) (fun t _ => w t))
  exact (bridge_pencil d ku dx dy).trans ((p.change ru nu _ _).trans
    (((p.change rv (fun h => nl ((d.origin lv).mpr h)) _ _).symm).trans
      (bridge_pencil d lv dx dy).symm))

theorem reciprocal_probe (nk : ¬ Origin Q k) (nl : ¬ Origin Q l) (h : Same Q k o l) :
    Same Q l o k := by
  obtain ⟨_,u,d,ku,ru⟩ := p.orbits.transitive k
  obtain ⟨v,lv⟩ := d.left l
  have nu := fun hz => nk ((d.origin ku).mpr hz)
  have sv := (p.change ru nu o v).mp (d.same ku (p.bridge_pin d) lv h)
  obtain ⟨_,g,ef,fe,_⟩ := p.exchange
  obtain ⟨_,da⟩ := g.left v
  obtain ⟨_,db⟩ := g.left u
  have ra := (p.low _).mpr (g.same ef (p.bridge_pin g) da sv)
  have na := fun hz => nl ((d.origin lv).mpr ((g.origin da).mpr hz))
  exact d.flip.same lv (p.bridge_pin d.flip) ku (g.flip.same da (p.bridge_pin g.flip) db
    ((p.change ra na _ _).mpr (g.same fe (p.bridge_pin g) db ((p.low _).mp ru))))

theorem common_silent (nz : ¬ Origin Q z) (nk : ¬ Origin Q k)
    (a : Same Q z o k) (b : Same Q z o l) : Aligned Q k l := by
  obtain ⟨D,_,d,zu,ru⟩ := p.orbits.transitive z
  have nu := fun hz => nz ((d.origin zu).mpr hz)
  obtain ⟨G,g,ef,_⟩ := p.exchange
  have send {x y v} (xy : Same Q z o x) (dx : D x y) (gy : G y v) : Radial Q e v :=
    (p.low _).mpr (g.same ef (p.bridge_pin g) gy
      ((p.change ru nu _ _).mp (d.same zu (p.bridge_pin d) dx xy)))
  obtain ⟨r,dk⟩ := d.left k
  obtain ⟨s,dl⟩ := d.left l
  obtain ⟨_,ga⟩ := g.left r
  obtain ⟨_,gb⟩ := g.left s
  have na := fun hz => nk ((d.origin dk).mpr ((g.origin ga).mpr hz))
  have r := (p.pencil (send a dk ga) na _).mpr (send b dl gb)
  exact four_aligned d.flip dk dl (four_aligned g.flip ga gb ⟨_,r,fun _ => Iff.rfl⟩)

end Spine

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

/-! ## NativePencilOrbitFourSeparation -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
open Seed Direction Generation
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e f o k l x y : X}
variable (p : Spine Q e f o)
include p

private theorem four_reverse (h : Q x y) : Q y x := by
  obtain ⟨_,_,g,dx,rx⟩ := p.orbits.transitive x
  obtain ⟨_,dy⟩ := g.left y
  exact (g.edge dy dx).mpr (p.reverse rx ((g.edge dx dy).mp h))

theorem separates (nk : ¬ Origin Q k) (nl : ¬ Origin Q l) (n : ¬ Aligned Q k l) :
    Generation.Separates Q k l := by
  intro x y a b
  obtain ⟨_,g,xo⟩ := p.move x
  obtain ⟨z,yz⟩ := g.total y
  have hz : Origin Q z := by
    intro t h
    have nz : ¬ Origin Q z := fun ho => ho t h
    exact n (p.common_silent nz nk (p.reciprocal_probe nk nz ((g.compare nk xo yz).mp a))
      (p.reciprocal_probe nl nz ((g.compare nl xo yz).mp b)))
  obtain rfl := p.pin hz
  intro t
  have probe (nt : ¬ Origin Q t) := (g.compare nt xo yz).mpr ident t (.inl rfl)
  exact ⟨fun h => (probe (fun ht => ht x (p.four_reverse h))).mp h,
    fun h => (probe (fun ht => ht y (p.four_reverse h))).mpr h⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
