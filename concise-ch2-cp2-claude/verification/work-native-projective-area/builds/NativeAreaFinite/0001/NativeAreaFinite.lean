import NativeAreaMeasure

/-! A finite chart observation uses actual endpoints and an ordinary inverse on the reciprocal branch. No exceptional output is specified. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (p : ReciprocalPanel Q e f i)
include p

def FiniteRatio (Q : X → X → Prop) (e f : X) (b : Bool) (x y z : X) :=
  if b then Measured Q e f x y z else
    ∃ o, Origin Q o ∧ ∃ w, AddPoint Q e f x w o ∧
      ∃ d, Measured Q e f w y d ∧ Inverse Q e f d z

variable {sign : Bool}

theorem finite_sound (g : FiniteRatio Q e f sign x y z) : Dual Q e sign x y z := by
  apply (signed_volume p sign x y z).mp
  cases sign
  · obtain ⟨_,ho,_,add,_,a,b⟩ := g
    exact ⟨_,ho,_,add,_,measure_forces p a,Or.inr b⟩
  · exact measure_forces p g

theorem finite_complete (clean : ¬ Q e e) (a : Projective.form Q e sign x y h)
    (nh : ¬ Origin Q h) (v : Dual Q e sign x y z) : FiniteRatio Q e f sign x y z := by
  have d := (signed_volume p sign x y z).mpr v
  cases sign
  · obtain ⟨_,ho,_,add,_,g,t⟩ := d
    have base := (volume_opposite_shift p ho add y h).mpr a
    have reg := (regular_iff p _ _).mp ⟨_,base,nh⟩
    refine ⟨_,ho,_,add,_,measure_frame p clean reg g,Or.resolve_left t ?_⟩
    obtain ⟨_,sh,c⟩ := (volume_iff p _ _ _).mp g
    obtain rfl := shift_eq p base sh
    exact fun k => nh ((p.cube_zero c).mp k.1)
  · have reg := (regular_iff p _ _).mp ⟨_,(p.form_iff _ _ _ _).mp a,nh⟩
    exact measure_frame p clean reg d

#print axioms FiniteRatio

#print axioms finite_sound
#print axioms finite_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
