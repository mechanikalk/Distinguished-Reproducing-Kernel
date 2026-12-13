import NativeFrameSolution

/-! Incidence and reversible tests on the unmarked space. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Same Corner AddPoint Plus Times)
open PencilMoves (zero_axis)
variable {X : Type} {Q D : X → X → Prop} {T : X → X → X → Prop}
variable {e f o a b c d j k x y z u v w t s : X}

/-- A translation may be undone at the level of the probe tests.
No associativity or group law is specified. -/
structure Reversible (Q : X → X → Prop) (T : X → X → X → Prop) : Prop extends ProbeSum Q T where
  onto : ∀ x z, ∃ y, T x y z
  back : ∀ {k x y z u v}, ¬ Origin Q k → T x y z → T x u v → Same Q k z v → Same Q k y u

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

theorem flip (h : Same Q k x y) : Same Q k y x := fun t ht => (h t ht).symm

theorem link (h : Same Q k x y) (g : Same Q k y z) : Same Q k x z :=
  fun t ht => (h t ht).trans (g t ht)

theorem ident : Same Q k x x := fun _ _ => Iff.rfl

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
#print axioms Incidence
#print axioms Movements
#print axioms Incidence.swap
#print axioms Incidence.coords
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

