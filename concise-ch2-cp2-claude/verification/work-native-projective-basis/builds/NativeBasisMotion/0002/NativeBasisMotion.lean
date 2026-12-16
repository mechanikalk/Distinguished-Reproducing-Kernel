import NativeBasisBase

/-! A correspondence preserving incidence preserves the condition
that a pairing equals the unit. The opposite of a point is used
only as a witness for an intrinsic sum with value zero. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open NativeIncidencePlane (Origin Opposite Pairing)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y u v : X} {S : X → X → Prop}

theorem motion_of_three (h : Three Q e f i) : ∃ S, Bridge Q Q S ∧ S e i :=
  ⟨_,(phase_action h).bridge h,phase_unit h⟩

theorem motion_pole (p : Seed.ReciprocalPanel Q e f i) (b : Bridge Q Q S)
    (sx : S x u) (sy : S y v) : Pairing Q e f x y e ↔ Pairing Q e f u v e := by
  obtain ⟨o,ho⟩ := p.reflection.origin
  obtain ⟨m,sum⟩ := p.moves.point_solve p.reflection x o
  obtain ⟨_,sm⟩ := b.left m
  obtain ⟨_,so⟩ := b.left o
  have add := p.moves.point_comm p.reflection sum
  have intrinsic := (p.incidence.intrinsic_sum p.movements _ _ _).mp add
  have image := (p.incidence.intrinsic_sum p.movements _ _ _).mpr
    ((b.intrinsic sm sx so).mp intrinsic)
  exact (p.opposite_pair ho add y).symm.trans
    ((b.edge sm sy).trans (p.opposite_pair ((b.origin so).mp ho) image v))

theorem turn_of_motion (p : Seed.ReciprocalPanel Q e f i)
    (act : ∃ S, Bridge Q Q S ∧ S e i) : ∃ j, Opposite Q e f i j ∧ Q i j := by
  obtain ⟨_,b,step⟩ := act
  obtain ⟨o,ho⟩ := p.reflection.origin
  obtain ⟨m,neg⟩ := p.moves.solve ho (.inl rfl) (zero_axis ho)
  have rm := ((p.moves.vertical ho).mpr neg).axes.2.1
  have me := p.moves.times_one p.reflection rm
  obtain ⟨_,fixed,_,opp,edge⟩ := p.reflection
  have hit := (edge e m (.inl rfl) rm).mpr ⟨m,fixed.symm ▸ me,o,ho,neg⟩
  have minus := ((p.plus_iff _ _ _).mpr (p.moves.commute ho neg)).2.2.2
  have add := (p.incidence.intrinsic_sum p.movements _ _ _).mpr minus
  have unit := (p.opposite_pair ho add e).mp hit
  have pole := (motion_pole p b step step).mp unit
  refine ⟨_,opp,?_⟩
  obtain ⟨_,hz,sum⟩ := opp
  have reverse := ((p.plus_iff _ _ _).mpr (p.moves.commute hz sum)).2.2.2
  have other := (p.incidence.intrinsic_sum p.movements _ _ _).mpr reverse
  exact (p.symmetric _ _).mpr ((p.opposite_pair hz other i).mpr pole)

#print axioms motion_of_three
#print axioms motion_pole
#print axioms turn_of_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
