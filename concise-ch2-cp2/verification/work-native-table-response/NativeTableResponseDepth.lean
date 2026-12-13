import NativeTableResponseSequence
import NativeTableResponseAdvance
import NativeTableResponseInvert

/-! The second point advances by right multiplication by the doubled unit.
No such step on a mark can land at the unit. Cancelling that factor
recovers the preceding state at each of the three stages. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Plus Times)
open Projective (Mark)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z w t : X}
variable {U V : X → X → Prop} {h l : X}

theorem Run.cases (r : Run Q e U V z t) : (z=e ∧ t=e) ∨
    ∃ x y, Run Q e V U x y ∧ Advance Q e U V x z ∧ Advance Q e Eq Eq y t := by
  let Last := fun D E a b => (a=e ∧ b=e) ∨
    ∃ x y, Run Q e E D x y ∧ Advance Q e D E x a ∧ Advance Q e Eq Eq y b
  suffices g : Run Q e U V z t ∧ Last U V z t from g.2
  exact r (fun D E a b => Run Q e D E a b ∧ Last D E a b)
    (fun D E => ⟨start Q e D E,.inl ⟨rfl,rfl⟩⟩)
    (fun _ _ _ _ _ _ g u v => ⟨g.1.next u v,.inr ⟨_,_,g.1,u,v⟩⟩)

variable (p : Spine Q e f o)
include p

theorem depth_unit : Mark Q e e := by
  have m := Seed.moves p.incidence p.moves
  exact (Mark.zero p.origin).step ((p.incidence.projective_plus p.moves _ _ _).mpr
    (m.commute p.origin (m.plus_zero (.inl rfl) p.origin)))

theorem Run.mark (r : Run Q e U V z t) : Mark Q e t := by
  refine r (fun _ _ _ b => Mark Q e b) (fun _ _ => depth_unit p) ?_
  rintro _ _ _ _ _ _ m _ ⟨rd,_,_,rfl,rfl,g⟩
  exact mark_add p m m ((p.incidence.projective_plus p.moves _ _ _).mp
    ⟨m.radial,m.radial,rd,g⟩)

theorem depth_advance (two : Plus Q e f e e h) (mx : Mark Q e x) :
    Advance Q e Eq Eq x y ↔ Times Q e f x h y := by
  have mh := mark_add p (depth_unit p) (depth_unit p) two
  exact (advance_iff p (identity_dilation Q) (identity_dilation Q) rfl rfl
    (p.unit_left (.inl rfl)) two mx.radial).trans ⟨mark_central p mh,mark_central p mx⟩

theorem depth_forward (two : Plus Q e f e e h) (sq : Times Q e f h h l)
    (cu : Times Q e f l h t) (r : Return Q e U V z) : Run Q e U V z t := by
  obtain ⟨_,_,u,v,w⟩ := r
  have me := depth_unit p
  have mh := mark_add p me me two
  have first := (depth_advance p two me).mpr (p.unit_left mh.radial)
  have second := (depth_advance p two mh).mpr sq
  have third := (depth_advance p two (mark_mul p mh mh sq)).mpr cu
  exact (((start Q e V U).next u first).next v second).next w third

theorem Run.peel (fresh : NoReturn Q e) (two : Plus Q e f e e h) (mx : Mark Q e x)
    (prod : Times Q e f x h t) (r : Run Q e U V z t) :
    ∃ w, Run Q e V U w x ∧ Advance Q e U V w z := by
  rcases r.cases with ⟨_,te⟩|⟨w,y,prev,m,n⟩
  · exact (marked_double_ne_unit p fresh two mx (te ▸ prod)).elim
  · have nh := fresh (depth_unit p) ((p.incidence.projective_plus p.moves _ _ _).mpr two)
    have eq := p.cancel_right nh ((depth_advance p two (prev.mark p)).mp n) prod
    exact ⟨w,eq ▸ prev,m⟩

theorem Run.initial (fresh : NoReturn Q e) (two : Plus Q e f e e h)
    (r : Run Q e U V z e) : z=e := by
  rcases r.cases with ⟨eq,_⟩|⟨_,_,prev,_,adv⟩
  · exact eq
  · have m := prev.mark p
    exact (marked_double_ne_unit p fresh two m ((depth_advance p two m).mp adv)).elim

theorem depth (a : Anchor Q e) (two : Plus Q e f e e h) (sq : Times Q e f h h l)
    (cu : Times Q e f l h t) : Run Q e U V z t ↔ Return Q e U V z := by
  refine ⟨fun r => ?_,depth_forward p two sq cu⟩
  have fresh : NoReturn Q e := no_return p a
  have me := depth_unit p
  have mh := mark_add p me me two
  obtain ⟨_,b,w⟩ := r.peel p fresh two (mark_mul p mh mh sq) cu
  obtain ⟨_,d,v⟩ := b.peel p fresh two mh sq
  obtain ⟨_,g,u⟩ := d.peel p fresh two me (p.unit_left mh.radial)
  exact ⟨_,_,g.initial p fresh two ▸ u,v,w⟩

#print axioms Run.cases
#print axioms depth_unit
#print axioms Run.mark
#print axioms depth_advance
#print axioms depth_forward
#print axioms Run.peel
#print axioms Run.initial
#print axioms depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
