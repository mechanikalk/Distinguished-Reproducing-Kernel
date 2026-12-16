import NativeSeedCube

/-! Only these comparisons refer to the earlier indexed power. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Plus Times Pairing AddPoint Same)
open PencilMoves (zero_axis product_axis signed_axis gram_axis)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z w a b c d u v k t : X} {s : Bool}

open NativeIncidencePlane (Power KernelGraph Reciprocal)
namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem cube_iff (a z : X) : Cube Q e a z ↔ Power Q e f a 3 z := by
  constructor
  · rintro ⟨b,square,cube⟩
    have ra := square.1
    exact ⟨b,⟨a,⟨e,⟨ra,rfl⟩,h.moves.one_times ra⟩,(h.times_iff _ _ _).mp square⟩,
      (h.times_iff _ _ _).mp cube⟩
  · rintro ⟨b,⟨w,⟨_,⟨ra,rfl⟩,first⟩,second⟩,third⟩
    have eq := (h.moves.full_rays h.reflection h.projection).single first (h.moves.one_times ra)
    exact ⟨b,(h.times_iff _ _ _).mpr (eq ▸ second),(h.times_iff _ _ _).mpr third⟩

theorem dual_iff (s : Bool) (x y z : X) : Dual Q e s x y z ↔ KernelGraph Q e f s x y z := by
  have reciprocal (d : X) : ((Origin Q d ∧ Origin Q z) ∨ Projective.inverse Q e d z) ↔
      Reciprocal Q e f d z := or_congr Iff.rfl (h.inverse_iff d z)
  constructor
  · rintro ⟨a,form,g⟩
    obtain ⟨b,pair,sum⟩ := (h.form_iff _ _ _ _).mp form
    refine ⟨b,a,pair,?_⟩
    cases s
    · obtain ⟨d,c,inv⟩ := g
      exact ⟨sum,d,(h.cube_iff _ _).mp c,(reciprocal d).mp inv⟩
    · exact ⟨sum,(h.cube_iff _ _).mp g⟩
  · rintro ⟨b,a,pair,g⟩
    cases s
    · obtain ⟨sub,d,c,inv⟩ := g
      exact ⟨a,(h.form_iff _ _ _ _).mpr ⟨b,pair,sub⟩,d,(h.cube_iff _ _).mpr c,
        (reciprocal d).mpr inv⟩
    · exact ⟨a,(h.form_iff _ _ _ _).mpr ⟨b,pair,g.1⟩,(h.cube_iff _ _).mpr g.2⟩

#print axioms cube_iff
#print axioms dual_iff
end ReciprocalPanel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

