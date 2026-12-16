import NativeStateSymmetryRelation
import NativeStateSymmetryAxial
import NativeStateSymmetryMetrics

/-! A full correspondence of compact readings recovers incidence,
the marked unit and the choice between quadrance and spread. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Radial)
open Projective (quadrance spread metric)
variable {X : Type} {Q P D : X → X → Prop}
variable {e f g x y z o u v w : X}
variable {A B : X → X → X → Prop}

theorem Corresponds.missing (c : Corresponds D A B) (dz : D z w) :
    Flow.Missing A z ↔ Flow.Missing B w :=
  and_congr (c.1.exists_iff fun dx => c.1.exists_iff fun dy => c.2 dx dy dz)
    (c.1.exists_iff fun dx => c.1.all_iff fun dy => not_congr (c.2 dx dy dz))

theorem Corresponds.contact (c : Corresponds D A B) :
    Bridge (Flow.Contact A) (Flow.Contact B) D :=
  ⟨c.1.1,c.1.2,fun dx dy => c.1.exists_iff fun dz =>
    and_congr (c.2 dx dy dz) (c.missing dz)⟩

theorem Corresponds.diagonal (c : Corresponds D A B) (dz : D z w) :
    Flow.Diagonal A z ↔ Flow.Diagonal B w :=
  c.1.exists_iff fun dx => c.2 dx dx dz

theorem Corresponds.unit_mark (c : Corresponds D A B) (dz : D z w) :
    Flow.UnitMark A z ↔ Flow.UnitMark B w :=
  and_congr (or_congr (c.diagonal dz) (c.missing dz)) (not_congr (c.contact.origin dz))

theorem channel_kind (c : Corresponds D A B) : Flow.IsQuadrance A ↔ Flow.IsQuadrance B :=
  c.1.exists_iff fun dz => and_congr (c.diagonal dz) (c.contact.origin dz)

theorem channel_unit (h : Pointed Q e) (a : Flow.Channel Q e A) :
    Equivalent Q (Flow.Contact A) ∧ ∀ x, Flow.UnitMark A x ↔ x=e := by
  obtain ⟨_,_,t⟩ := h
  obtain ⟨p,u,c⟩ := presentation_iff.mp t
  exact Polar.identify p u ((central_iff p).mp c) a

theorem from_channel (h : Pointed Q e) (k : Pointed P g) (a : Flow.Channel Q e A)
    (b : Flow.Channel P g B) (c : Corresponds D A B) : Bridge Q P D ∧ D e g := by
  obtain ⟨l,u⟩ := channel_unit h a
  obtain ⟨r,v⟩ := channel_unit k b
  obtain ⟨w,dw⟩ := c.1.1 e
  have eq := (v w).mp ((c.unit_mark dw).mp ((u e).mpr rfl))
  exact ⟨⟨c.1.1,c.1.2,fun dx dy => (l _ _).trans
    ((c.contact.edge dx dy).trans (r _ _).symm)⟩,eq ▸ dw⟩

theorem reading_diagonal (p : Spine Q e f o) (a : Anchor Q e) (x : X) :
    metric Q e true x x o e := by
  obtain ⟨_,_,⟨d,den,r,inv,_⟩,_⟩ := metric_value p a x x
  obtain ⟨h,u,k,v,m⟩ := id den
  obtain ⟨_,_,_,single⟩ := form_value p true x x
  obtain rfl := (single _ u).trans (single _ v).symm
  have star := (projective_star_iff p).mpr (adjoint_conjugate p a (form_hermitian p u u))
  have add := (Seed.moves p.incidence p.moves).plus_zero (.inl rfl) p.origin
  exact ⟨d,den,r,inv,h,u,h,star,d,m,inv,(p.incidence.projective_plus p.moves _ _ _).mpr add⟩

theorem reading_quadrance (h : Pointed Q e) (a : Agree A (quadrance Q e true)) :
    Flow.IsQuadrance A := by
  obtain ⟨l,_⟩ := channel_unit h (.inl a)
  obtain ⟨_,o,t⟩ := h
  obtain ⟨p,m,_⟩ := presentation_iff.mp t
  exact ⟨o,⟨o,(a _ _ _).mpr ⟨e,reading_diagonal p m o⟩⟩,(l.origin o).mp p.origin⟩

theorem reading_spread (h : Pointed Q e) (a : Agree A (spread Q e true)) :
    ¬ Flow.IsQuadrance A := by
  obtain ⟨l,_⟩ := channel_unit h (.inr a)
  obtain ⟨_,_,t⟩ := h
  obtain ⟨p,m,_⟩ := presentation_iff.mp t
  rintro ⟨z,⟨x,g⟩,hz⟩
  obtain ⟨_,v⟩ := (a _ _ _).mp g
  obtain ⟨_,_,_,single⟩ := metric_value p m x x
  have eq := (single _ _ v).2.trans (single _ _ (reading_diagonal p m x)).2.symm
  exact p.unit (eq ▸ (l.origin z).mpr hz)

theorem channel_no_swap (h : Pointed Q e) (k : Pointed P g) :
    ¬ Corresponds D (quadrance Q e true) (spread P g true) :=
  fun c => reading_spread k (fun _ _ _ => Iff.rfl)
    ((channel_kind c).mp (reading_quadrance h (fun _ _ _ => Iff.rfl)))

theorem channel_iff (h : Pointed Q e) (k : Pointed P g)
    (a : Flow.Channel Q e A) (b : Flow.Channel P g B) :
    Corresponds D A B ↔ Bridge Q P D ∧ D e g ∧ (Flow.IsQuadrance A ↔ Flow.IsQuadrance B) := by
  constructor
  · intro c
    obtain ⟨d,v⟩ := from_channel h k a b c
    exact ⟨d,v,channel_kind c⟩
  rintro ⟨d,m,kind⟩
  have carry :
      Carries D (quadrance Q e true) (quadrance P g true) ∧
      Carries D (spread Q e true) (spread P g true) := by
    obtain ⟨_,_,j⟩ := id h
    obtain ⟨_,_,l⟩ := k
    have p := j.realizes.spine
    have s := l.realizes.spine
    exact ⟨carry_quadrance p s d m true,carry_spread p s d m true⟩
  refine ⟨⟨d.left,d.right⟩,?_⟩
  rcases a with a|a <;> rcases b with b|b
  · exact fun dx dy dz => (a _ _ _).trans ((carry.1 dx dy dz).trans (b _ _ _).symm)
  · exact (reading_spread k b (kind.mp (reading_quadrance h a))).elim
  · exact (reading_spread h a (kind.mpr (reading_quadrance k b))).elim
  · exact fun dx dy dz => (a _ _ _).trans ((carry.2 dx dy dz).trans (b _ _ _).symm)

#print axioms Corresponds.missing
#print axioms Corresponds.contact
#print axioms Corresponds.diagonal
#print axioms Corresponds.unit_mark
#print axioms channel_kind
#print axioms channel_unit
#print axioms from_channel
#print axioms reading_diagonal
#print axioms reading_quadrance
#print axioms reading_spread
#print axioms channel_no_swap
#print axioms channel_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
