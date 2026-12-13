import NativeContinuitySignedBase

/-! Translate a difference of two unit-step marks back by one step
on both sides. Clearing both denominators then gives signed addition
even when the two input ratios have opposite signs. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Plus Times Opposite Conjugate)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z o a b c d r s t u v : X}

variable (m : Mobile Q e f i)
include m

theorem sr_mark_gap (ma : Mark Q e a) (mb : Mark Q e b) (gap : Plus Q e f a c b) :
    SignedRatio Q e c := by
  have p := m.panel
  have g := p.moves
  have l := p.ring
  obtain ⟨o,ho⟩ := m.tests.origin
  refine mb.induction (fun b => ∀ a, Mark Q e a → Plus Q e f a c b → SignedRatio Q e c)
    ?_ ?_ a ma gap
  · intro b hz a k add
    exact sr_neg m (sr_mark m k) ⟨b,hz,add⟩
  · intro y z my ih yz a k add
    rcases Seed.mark_cases k with hz|⟨x,mx,xa⟩
    · have eq := g.cancel ho add (g.commute ho (g.plus_zero yz.2.2.1 hz))
      exact eq.symm ▸ sr_mark m (my.step yz)
    · obtain ⟨_,_,v,_⟩ := l.plus _ _ ((p.plus_iff _ _ _).mpr add).2.1 mx.radial
      have side := (p.plus_iff _ _ _).mpr (g.commute ho add)
      have back := (l.plus_assoc _ _ _ _ _ _ v.1 mx.radial l.one v xa).mpr side
      have eq := g.cancel ho (g.commute ho ((p.plus_iff _ _ _).mp back))
        (g.commute ho ((p.plus_iff _ _ _).mp yz))
      exact ih x mx (eq ▸ g.commute ho ((p.plus_iff _ _ _).mp v))

theorem sr_div_pos (ha : Positive Q e a) (hb : SignedRatio Q e b)
    (mul : Times Q e f a c b) : SignedRatio Q e c := by
  have h := m.panel
  obtain ⟨no,p,r,t⟩ := h.toPanel
  obtain ⟨_,ri,inv,_⟩ := p.divide t (pos_axis m ha) (pos_nonzero m ha) (.inl rfl)
  obtain ⟨_,prod⟩ := p.product_exists r t ri (sr_axis m hb)
  have eq := p.undo r t no (h.drawing_comm inv) mul prod
  exact eq.symm ▸ sr_mul_pos m (pos_inv m ha inv) hb prod

theorem sr_pos_gap (ha : Positive Q e a) (hb : Positive Q e b) (gap : Plus Q e f a c b) :
    SignedRatio Q e c := by
  have p := m.panel
  have r := p.ring
  obtain ⟨_,_,dx,nx,x⟩ := ha
  obtain ⟨_,_,dy,ny,y⟩ := hb
  obtain ⟨D,rd,d,_⟩ := r.times _ _ dx.1.radial dy.1.radial
  obtain ⟨_,_,t,_⟩ := r.times _ _ dy.1.radial nx.1.radial
  obtain ⟨_,_,u,_⟩ := r.times _ _ dx.1.radial ny.1.radial
  have rev := (r.commutative _ _ _ dx.1.radial dy.1.radial).2.mp d
  have ca := (r.times_assoc _ _ _ _ _ _ dy.1.radial dx.1.radial x.2.1 rev x).mpr t
  have cb := (r.times_assoc _ _ _ _ _ _ dx.1.radial dy.1.radial y.2.1 d y).mpr u
  have add := (p.plus_iff _ _ _).mpr gap
  obtain ⟨_,_,dc,_⟩ := r.times _ _ rd add.2.1
  have scaled := (r.distributive _ _ _ _ _ _ _ rd x.2.1 add.2.1 add ca dc).mp cb
  have value := sr_mark_gap m (p.mark_mul dy.1 nx.1 t) (p.mark_mul dx.1 ny.1 u)
    ((p.plus_iff _ _ _).mp scaled)
  have positive : Positive Q e D :=
    ⟨e,_,⟨p.mark_unit,m.tests.unit⟩,pos_mark_product m dx dy d,
      (p.times_iff _ _ _).mpr (p.moves.one_times rd)⟩
  exact sr_div_pos m positive value ((p.times_iff _ _ _).mp dc)

theorem sr_mixed (pa : Positive Q e a) (pb : Positive Q e b)
    (neg : Opposite Q e f x a) (sum : Plus Q e f x b c) : SignedRatio Q e c := by
  obtain ⟨no,p,r,t⟩ := m.panel.toPanel
  obtain ⟨_,ho,g⟩ := sr_opp_flip m neg
  have zero := p.commute ho (p.plus_zero (pos_axis m pb) ho)
  exact sr_pos_gap m pa pb (p.regroup r t no g sum zero)

theorem sr_add (ha : SignedRatio Q e a) (hb : SignedRatio Q e b)
    (ab : Plus Q e f a b c) : SignedRatio Q e c := by
  have h := m.panel
  obtain ⟨no,p,r,t⟩ := h.toPanel
  obtain ⟨_,ho⟩ := m.tests.origin
  have zero {x y z : X} (hx : SignedRatio Q e x) (hy : Origin Q y)
      (g : Plus Q e f x y z) : SignedRatio Q e z :=
    p.single ho (p.plus_zero (sr_axis m hx) hy) g ▸ hx
  have ha' := ha
  rcases ha with hz|u|⟨_,u,k⟩
  · exact zero hb hz (p.commute ho ab)
  · rcases hb with hz|v|⟨_,v,l⟩
    · exact zero ha' hz ab
    · exact .inr (.inl (pos_add m u v ab))
    · exact sr_mixed m v u ((h.opposite_iff _ _).mp l) (p.commute ho ab)
  · rcases hb with hz|v|⟨_,v,l⟩
    · exact zero ha' hz ab
    · exact sr_mixed m u v ((h.opposite_iff _ _).mp k) ab
    · obtain ⟨_,sum⟩ := p.sum_exists ho (pos_axis m u) (pos_axis m v)
      have neg := p.opposite_sum r t no ab sum ((h.opposite_iff _ _).mp k)
        ((h.opposite_iff _ _).mp l)
      exact .inr (.inr ⟨_,pos_add m u v sum,(h.opposite_iff _ _).mpr neg⟩)

#print axioms sr_mark_gap
#print axioms sr_div_pos
#print axioms sr_pos_gap
#print axioms sr_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
