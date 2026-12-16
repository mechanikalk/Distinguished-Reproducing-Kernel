import NativeSeedCoordinates
import NativeSeedLines

/-! Scalar graphs on a marked ray, evaluated using only reciprocal
incidence tests. Inversion includes the action on arbitrary factors. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Plus Times Opposite Difference Conjugate Inverse Bit)
open PencilMoves (zero_axis product_axis cancel_factor)
open Projective (minus opposite star inverse bit both either)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z o a b c t s : X}

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem plus_iff (x y z : X) : Projective.plus Q e x y z ↔ Plus Q e f x y z :=
  h.incidence.projective_plus h.movements x y z

theorem times_iff (x y z : X) : Projective.times Q e x y z ↔ Times Q e f x y z :=
  h.incidence.projective_times h.movements x y z

theorem minus_iff (x y z : X) : minus Q e x y z ↔ Difference Q e f x y z :=
  h.plus_iff y z x

theorem opposite_iff (x y : X) : opposite Q e x y ↔ Opposite Q e f x y :=
  exists_congr fun o => and_congr Iff.rfl (h.plus_iff x y o)

theorem star_iff (x y : X) : star Q e x y ↔ Conjugate Q e f x y := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun w => imp_congr Iff.rfl ?_))
  have test : (∃ c, Projective.times Q e w y c ∧ opposite Q e e c) ↔
      (∃ c, Times Q e f w y c ∧ Opposite Q e f e c) :=
    exists_congr fun c => and_congr (h.times_iff w y c) (h.opposite_iff e c)
  exact ⟨fun t => t.trans test,fun t => t.trans test.symm⟩

theorem inverse_iff (x y : X) : inverse Q e x y ↔ Inverse Q e f x y :=
  h.times_iff x y e

theorem inverse_laws (rx : Radial Q e x) :
    ¬ Origin Q x ↔ ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧
      inverse Q e x y ∧ inverse Q e y x ∧
      (∀ z, inverse Q e x z ∨ inverse Q e z x → z=y) ∧
      ∀ b c d, Projective.times Q e y b c → Projective.times Q e x c d → b=d := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  constructor
  · intro nx
    obtain ⟨y,ry,ny,t,u,unique⟩ := p.two_sided_inverse r pr h.no_box rx nx
    exact ⟨y,ry,ny,(h.inverse_iff x y).mpr t,(h.inverse_iff y x).mpr u,
      fun z g => unique z ((or_congr (h.inverse_iff x z) (h.inverse_iff z x)).mp g),
      fun _ _ _ a b => p.undo r pr h.no_box t ((h.times_iff _ _ _).mp a) ((h.times_iff _ _ _).mp b)⟩
  · rintro ⟨_,_,_,t,_⟩
    exact (p.factors_nonzero r pr ((h.inverse_iff _ _).mp t) (p.unit_from_reflection r)).1

theorem bit_iff (x : X) : bit Q e x ↔ Origin Q x ∨ x=e := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  apply (h.times_iff x x x).trans
  constructor
  · intro t
    have rx := product_axis t
    rcases p.origin_split r rx with zero|nonzero
    · exact .inl zero
    · exact .inr (cancel_factor (p.full_rays r pr) nonzero t (p.times_one r rx))
  · rintro (zero|rfl)
    · exact h.mul_zero (zero_axis zero) zero
    · exact p.times_one r (.inl rfl)

#print axioms plus_iff
#print axioms times_iff
#print axioms minus_iff
#print axioms opposite_iff
#print axioms star_iff
#print axioms inverse_iff
#print axioms inverse_laws
#print axioms bit_iff

end ReciprocalPanel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

