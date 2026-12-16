import NativeContinuityBounds

/-! Work with ratios of nonzero marks. The sum and product laws use a
common denominator on the first line. Closure of the norm image gives
a representative of each positive ratio. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Plus Times Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z o a b c d r s t u v : X}

variable (m : Mobile Q e f i)
include m

omit m in
theorem pos_axis (_m : Mobile Q e f i) (ha : Positive Q e a) : Radial Q e a := by
  obtain ⟨_,_,_,_,g⟩ := ha
  exact g.2.1

theorem pos_unit : Positive Q e e := by
  have u := And.intro m.panel.mark_unit m.tests.unit
  exact ⟨e,e,u,u,(m.panel.times_iff _ _ _).mpr (m.panel.moves.one_times (.inl rfl))⟩

theorem pos_nonzero (ha : Positive Q e a) : ¬ Origin Q a := by
  obtain ⟨_,_,_,n,t⟩ := ha
  have p := m.panel
  exact (p.moves.factors_nonzero p.reflection p.projection ((p.times_iff _ _ _).mp t) n.2).2

theorem pos_mark_sum (ma : Mark Q e a ∧ ¬ Origin Q a) (mb : Mark Q e b ∧ ¬ Origin Q b)
    (ab : Projective.plus Q e a b c) : Mark Q e c ∧ ¬ Origin Q c := by
  have p := m.panel
  refine ⟨p.mark_add ma.1 mb.1 ab,?_⟩
  obtain ⟨_,k,next⟩ := (Seed.mark_cases mb.1).resolve_left mb.2
  obtain ⟨_,_,g,_⟩ := p.ring.plus _ _ ma.1.radial k.radial
  exact p.no_return m.bootstrap.clean (p.mark_add ma.1 k g)
    ((p.ring.plus_assoc _ _ _ _ _ _ ma.1.radial k.radial p.ring.one g next).mpr ab)

theorem pos_mark_product (ma : Mark Q e a ∧ ¬ Origin Q a) (mb : Mark Q e b ∧ ¬ Origin Q b)
    (ab : Projective.times Q e a b c) : Mark Q e c ∧ ¬ Origin Q c := by
  have p := m.panel
  refine ⟨p.mark_mul ma.1 mb.1 ab,?_⟩
  intro ho
  have eq := cancel_factor p.incidence.rays ma.2 ((p.times_iff _ _ _).mp ab)
    (p.mul_zero ma.1.radial ho)
  exact mb.2 (eq.symm ▸ ho)

theorem pos_add (ha : Positive Q e a) (hb : Positive Q e b) (ab : Plus Q e f a b c) :
    Positive Q e c := by
  have p := m.panel
  have r := p.ring
  obtain ⟨_,_,dx,nx,x⟩ := ha
  obtain ⟨_,_,dy,ny,y⟩ := hb
  obtain ⟨_,rd,d,_⟩ := r.times _ _ dx.1.radial dy.1.radial
  obtain ⟨_,rt,t,_⟩ := r.times _ _ dy.1.radial nx.1.radial
  obtain ⟨_,ru,u,_⟩ := r.times _ _ dx.1.radial ny.1.radial
  obtain ⟨_,_,sum,_⟩ := r.plus _ _ rt ru
  have rev := (r.commutative _ _ _ dx.1.radial dy.1.radial).2.mp d
  have ca := (r.times_assoc _ _ _ _ _ _ dy.1.radial dx.1.radial x.2.1 rev x).mpr t
  have cb := (r.times_assoc _ _ _ _ _ _ dx.1.radial dy.1.radial y.2.1 d y).mpr u
  exact ⟨_,_,pos_mark_product m dx dy d,
    pos_mark_sum m (pos_mark_product m dy nx t) (pos_mark_product m dx ny u) sum,
    (r.distributive _ _ _ _ _ _ _ rd x.2.1 y.2.1 ((p.plus_iff _ _ _).mpr ab) ca cb).mpr sum⟩

theorem pos_mul (ha : Positive Q e a) (hb : Positive Q e b) (ab : Times Q e f a b c) :
    Positive Q e c := by
  have p := m.panel
  have r := p.ring
  obtain ⟨_,_,dx,nx,x⟩ := ha
  obtain ⟨_,_,dy,ny,y⟩ := hb
  obtain ⟨_,rd,d,_⟩ := r.times _ _ dx.1.radial dy.1.radial
  obtain ⟨_,_,n,_⟩ := r.times _ _ nx.1.radial ny.1.radial
  obtain ⟨_,_,t,_⟩ := r.times _ _ dy.1.radial nx.1.radial
  have rev := (r.commutative _ _ _ dx.1.radial dy.1.radial).2.mp d
  have ca := (r.times_assoc _ _ _ _ _ _ dy.1.radial dx.1.radial x.2.1 rev x).mpr t
  have nxdy := (r.commutative _ _ _ dy.1.radial nx.1.radial).2.mp t
  have out := (r.times_assoc _ _ _ _ _ _ nx.1.radial dy.1.radial y.2.1 nxdy y).mpr n
  exact ⟨_,_,pos_mark_product m dx dy d,pos_mark_product m nx ny n,
    (r.times_assoc _ _ _ _ _ _ rd x.2.1 y.2.1 ca ((p.times_iff _ _ _).mpr ab)).mp out⟩

theorem pos_inv (ha : Positive Q e a) (inv : Times Q e f a b e) : Positive Q e b := by
  have p := m.panel
  have r := p.ring
  obtain ⟨_,_,d,n,x⟩ := ha
  have h := (p.times_iff _ _ _).mpr inv
  obtain ⟨_,ho⟩ := m.tests.origin
  exact ⟨_,_,n,d,(r.times_assoc _ _ _ _ _ _ d.1.radial x.2.1 h.2.1 x h).mpr
    (r.identities _ _ ho d.1.radial).2.1⟩

theorem pos_div (ha : Positive Q e a) (hb : Positive Q e b) :
    ∃ c, Positive Q e c ∧ Times Q e f a c b := by
  obtain ⟨no,p,r,t⟩ := m.panel.toPanel
  obtain ⟨_,ri,inv,_⟩ := p.divide t (pos_axis m ha) (pos_nonzero m ha) (.inl rfl)
  obtain ⟨_,prod⟩ := p.product_exists r t ri (pos_axis m hb)
  obtain ⟨_,_,g,_⟩ := p.divide t (pos_axis m ha) (pos_nonzero m ha) (pos_axis m hb)
  have eq := p.undo r t no (m.panel.drawing_comm inv) g prod
  exact ⟨_,pos_mul m (pos_inv m ha inv) hb prod,eq ▸ g⟩

theorem pos_half (ha : Positive Q e a) : ∃ b, Positive Q e b ∧ Plus Q e f b b a := by
  obtain ⟨no,p,r,t⟩ := m.panel.toPanel
  obtain ⟨_,ho⟩ := m.tests.origin
  obtain ⟨_,sum⟩ := p.sum_exists ho (a:=e) (b:=e) (.inl rfl) (.inl rfl)
  obtain ⟨_,hb,g⟩ := pos_div m (pos_add m (pos_unit m) (pos_unit m) sum) ha
  have one := p.one_times (pos_axis m hb)
  exact ⟨_,hb,p.right_dist r t no sum one one g⟩

theorem pos_mark_rep (ma : Mark Q e a) : Represented Q e f a := by
  have p := m.panel
  have one : Represented Q e f e :=
    ⟨e,e,p.moves.conj_unit p.reflection,p.moves.one_times (.inl rfl)⟩
  refine ma (Represented Q e f) ?_ ?_
  · intro o ho
    exact ⟨o,o,p.mark_fixed (.zero ho),p.mul_zero (zero_axis ho) ho⟩
  · intro x y rep step
    exact m.bootstrap.norms x e y rep one ((p.plus_iff _ _ _).mp step)

theorem pos_rep (ha : Positive Q e a) : Represented Q e f a := by
  obtain ⟨_,p,r,t⟩ := m.panel.toPanel
  obtain ⟨_,_,d,n,g⟩ := ha
  obtain ⟨x,hx⟩ := pos_mark_rep m d.1
  obtain ⟨_,hy⟩ := pos_mark_rep m n.1
  have nz : ¬ Origin Q x := by
    intro ho
    obtain ⟨_,cj,mul⟩ := hx
    exact d.2 ((p.norm_zero r t cj (m.panel.drawing_comm mul)).mpr ho)
  obtain ⟨z,_,hz,div⟩ := Basis.norm_ratio m.panel hx nz hy
  exact ⟨z,cancel_factor m.tests.rays d.2 div ((m.panel.times_iff _ _ _).mp g) ▸ hz⟩

#print axioms pos_axis
#print axioms pos_unit
#print axioms pos_nonzero
#print axioms pos_add
#print axioms pos_mul
#print axioms pos_inv
#print axioms pos_div
#print axioms pos_half
#print axioms pos_mark_rep
#print axioms pos_rep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
