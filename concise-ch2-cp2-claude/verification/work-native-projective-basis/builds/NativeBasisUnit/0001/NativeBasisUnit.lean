import NativeBasisCriteria

/-! A common diagonal reading is necessarily the unit. The pole
identity turns that equality into incidence with the opposite point. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open NativeIncidencePlane (Opposite Pairing)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

theorem turn_of_equal (p : Seed.ReciprocalPanel Q e f i)
    (w : ∃ t, Pairing Q e f e e t ∧ Pairing Q e f i i t) :
    ∃ j, Opposite Q e f i j ∧ Q i j := by
  obtain ⟨_,ee,ii⟩ := w
  have eq := p.moves.pairing_unique p.reflection p.projection ee (p.moves.unit_pairing p.reflection)
  obtain ⟨_,_,_,opp,_⟩ := p.reflection
  refine ⟨_,opp,?_⟩
  obtain ⟨_,ho,sum⟩ := opp
  have reverse := ((p.plus_iff _ _ _).mpr (p.moves.commute ho sum)).2.2.2
  have add := (p.incidence.intrinsic_sum p.movements _ _ _).mpr reverse
  exact (p.symmetric _ _).mpr ((p.opposite_pair ho add i).mpr (eq ▸ ii))

theorem equal_of_motion (p : Seed.ReciprocalPanel Q e f i) (act : Orbit Q e i) :
    ∃ t, Pairing Q e f e e t ∧ Pairing Q e f i i t := by
  obtain ⟨_,b,step⟩ := act
  have unit := p.moves.unit_pairing p.reflection
  exact ⟨e,unit,(motion_pole p b step step).mp unit⟩

#print axioms turn_of_equal
#print axioms equal_of_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
