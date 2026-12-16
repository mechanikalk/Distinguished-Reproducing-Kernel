import NativeBasisCriteria

/-! An axial representative of the squared radius can be specified
by a shared pairing value. Passage between that witness and the
projective test needs just a reciprocal panel. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open NativeIncidencePlane (Same Radial Pairing)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

theorem radius_iff (p : Seed.ReciprocalPanel Q e f i) (x : X) :
    (∃ y t, Radial Q e y ∧ Pairing Q e f x x t ∧ Pairing Q e f y y t) ↔
    ∀ a, ProjectivePairing Q e x x a → ∃ y, Radial Q e y ∧ ProjectivePairing Q e y y a := by
  constructor
  · rintro ⟨y,t,ry,px,py⟩ a pa
    have eq := p.moves.pairing_unique p.reflection p.projection px ((p.pairing_iff _ _ _).mp pa)
    exact ⟨y,ry,(p.pairing_iff _ _ _).mpr (eq ▸ py)⟩
  · intro rep
    obtain ⟨t,px⟩ := p.moves.pairing_exists p.reflection p.projection x x
    obtain ⟨y,ry,py⟩ := rep t ((p.pairing_iff _ _ _).mpr px)
    exact ⟨y,t,ry,px,(p.pairing_iff _ _ _).mp py⟩

theorem all_radii (h : Three Q e f i) (reach : Seed.ReachedStep Q e f i) (x : X) :
    ∃ y t, Radial Q e y ∧ Pairing Q e f x x t ∧ Pairing Q e f y y t :=
  (radius_iff (Seed.panel_of_three h) x).mpr ((Seed.diagonals_iff h).mpr reach x)

theorem column_iff (h : Three Q e f i) :
    (∀ x, Same Q e e x → ∃ y t, Radial Q e y ∧ Pairing Q e f x x t ∧ Pairing Q e f y y t) ↔
      Seed.ReachedStep Q e f i := by
  refine ⟨fun col => ?_,fun reach x _ => all_radii h reach x⟩
  apply ((Seed.column_iff h).trans (Seed.diagonals_iff h)).mp
  exact fun x a c => (radius_iff (Seed.panel_of_three h) x).mp (col x c) a

#print axioms radius_iff
#print axioms all_radii
#print axioms column_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
