import NativeContinuityPositive

/-! Signed ratios are given by zero, a positive ratio, or a point whose
opposite is positive. Conjugation fixes them by cancellation of the
nonzero denominator. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Plus Times Opposite Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z o a b c d r s t u v : X}

def SignedRatio (Q : X → X → Prop) (e x : X) :=
  Origin Q x ∨ Positive Q e x ∨ ∃ y, Positive Q e y ∧ Projective.opposite Q e x y

variable (m : Mobile Q e f i)
include m

theorem sr_axis (ha : SignedRatio Q e a) : Radial Q e a := by
  rcases ha with ho|h|⟨_,_,_,_,g⟩
  · exact zero_axis ho
  · exact pos_axis m h
  · exact g.1

theorem sr_unit : SignedRatio Q e e := .inr (.inl (pos_unit m))

theorem sr_mark (ma : Mark Q e a) : SignedRatio Q e a := by
  rcases m.panel.moves.origin_split m.panel.reflection ma.radial with ho|ne
  · exact .inl ho
  · exact .inr (.inl ⟨e,a,⟨m.panel.mark_unit,m.tests.unit⟩,⟨ma,ne⟩,
      (m.panel.times_iff _ _ _).mpr (m.panel.moves.one_times ma.radial)⟩)

theorem sr_opp_flip (opp : Opposite Q e f a b) : Opposite Q e f b a := by
  obtain ⟨_,ho,g⟩ := opp
  exact ⟨_,ho,m.panel.moves.commute ho g⟩

theorem sr_opp_unique (u : Opposite Q e f a b) (v : Opposite Q e f a c) : b=c := by
  obtain ⟨_,ho,g⟩ := u
  obtain ⟨_,hz,l⟩ := v
  have p := m.panel.moves
  exact p.cancel ho g (p.zero_unique hz ho ▸ l)

theorem sr_neg (ha : SignedRatio Q e a) (opp : Opposite Q e f a b) : SignedRatio Q e b := by
  have p := m.panel
  rcases ha with ho|h|⟨_,u,g⟩
  · have same : Opposite Q e f a a := ⟨_,ho,p.moves.plus_zero (zero_axis ho) ho⟩
    exact .inl (sr_opp_unique m same opp ▸ ho)
  · exact .inr (.inr ⟨_,h,(p.opposite_iff _ _).mpr (sr_opp_flip m opp)⟩)
  · exact .inr (.inl (sr_opp_unique m ((p.opposite_iff _ _).mp g) opp ▸ u))

theorem sr_pos_fixed (ha : Positive Q e a) : Conjugate Q e f a a := by
  have h := m.panel
  obtain ⟨_,p,r,t⟩ := h.toPanel
  obtain ⟨_,_,d,n,g⟩ := ha
  obtain ⟨_,ca⟩ := p.conjugate_exists r g.2.1
  have u := (h.times_iff _ _ _).mp g
  have v := (p.conj_times r (h.mark_fixed d.1) ca (h.mark_fixed n.1)).mp u
  exact cancel_factor (p.full_rays r t) d.2 v u ▸ ca

theorem sr_fixed (ha : SignedRatio Q e a) : Conjugate Q e f a a := by
  have h := m.panel
  rcases ha with ho|u|⟨_,v,g⟩
  · exact h.mark_fixed (.zero ho)
  · exact sr_pos_fixed m u
  · obtain ⟨_,ca⟩ := h.moves.conjugate_exists h.reflection (by obtain ⟨_,_,w⟩ := g; exact w.1)
    have k := sr_opp_flip m ((h.opposite_iff _ _).mp g)
    have l := (h.moves.conj_opposite h.reflection (sr_pos_fixed m v) ca).mp k
    exact sr_opp_unique m l k ▸ ca

theorem sr_square (ha : SignedRatio Q e a) (xx : Times Q e f a a z) :
    Origin Q z ∨ Positive Q e z := by
  have p := m.panel
  rcases ha with ho|u|⟨_,v,g⟩
  · exact .inl (m.tests.rays.single (p.mul_zero (zero_axis ho) ho) xx ▸ ho)
  · exact .inr (pos_mul m u u xx)
  · have op := (p.opposite_iff _ _).mp g
    exact .inr (pos_mul m v v (Direction.opposite_product p op op xx))

theorem sr_mul_pos (ha : Positive Q e a) (hb : SignedRatio Q e b)
    (ab : Times Q e f a b c) : SignedRatio Q e c := by
  have h := m.panel
  obtain ⟨no,p,r,t⟩ := h.toPanel
  rcases hb with ho|v|⟨_,v,op⟩
  · exact .inl (m.tests.rays.single (h.mul_zero (pos_axis m ha) ho) ab ▸ ho)
  · exact .inr (.inl (pos_mul m ha v ab))
  · obtain ⟨_,ho,add⟩ := (h.opposite_iff _ _).mp op
    obtain ⟨_,prod⟩ := p.product_exists r t (pos_axis m ha) (pos_axis m v)
    have sum := p.left_dist r t no add ab prod (h.mul_zero (pos_axis m ha) ho)
    exact .inr (.inr ⟨_,pos_mul m ha v prod,_,ho,(h.plus_iff _ _ _).mpr sum⟩)

theorem sr_mul (ha : SignedRatio Q e a) (hb : SignedRatio Q e b)
    (ab : Times Q e f a b c) : SignedRatio Q e c := by
  have p := m.panel
  rcases ha with ho|u|⟨_,u,k⟩
  · exact .inl (m.tests.rays.single (p.mul_zero (sr_axis m hb) ho) (p.drawing_comm ab) ▸ ho)
  · exact sr_mul_pos m u hb ab
  · rcases hb with ho|v|⟨_,v,l⟩
    · exact .inl (m.tests.rays.single (p.mul_zero ((p.times_iff _ _ _).mpr ab).1 ho) ab ▸ ho)
    · exact sr_mul_pos m v (.inr (.inr ⟨_,u,k⟩)) (p.drawing_comm ab)
    · exact .inr (.inl (pos_mul m u v
        (Direction.opposite_product p ((p.opposite_iff _ _).mp k) ((p.opposite_iff _ _).mp l) ab)))

#print axioms sr_axis
#print axioms sr_mark
#print axioms sr_unit
#print axioms sr_neg
#print axioms sr_fixed
#print axioms sr_square
#print axioms sr_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
