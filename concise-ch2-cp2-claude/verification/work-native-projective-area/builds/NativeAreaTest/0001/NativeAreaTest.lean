import NativeAreaFinite

/-! Combine two constraints on the candidate table. Test one measured entry for each regular pair of opposite form values, anywhere in the table. -/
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

def Reflects (Q : X → X → Prop) (e f : X) (K : X → X → X → Prop) (b : Bool) :=
  ∀ x y u v h t z w, Projective.form Q e b x y h → Projective.form Q e b u v t →
    Opposite Q e f h t → K x y z → K u v w → Opposite Q e f z w

def Samples (Q : X → X → Prop) (e f : X) (K : X → X → X → Prop) (b : Bool) :=
  ∀ h, Radial Q e h → ¬ Origin Q h →
    ∃ x y t z, Projective.form Q e b x y t ∧ (h=t ∨ Opposite Q e f h t) ∧
      K x y z ∧ FiniteRatio Q e f b x y z

def Survey (Q : X → X → Prop) (e f : X) (K : X → X → X → Prop) (b : Bool) :=
  (∀ x y, ∃ z, K x y z) ∧ Reflects Q e f K b ∧ Samples Q e f K b

theorem mirror_value (a : Opposite Q e f x y) (b : Opposite Q e f x z) : y=z := by
  obtain ⟨_,ho,u⟩ := a
  obtain ⟨_,hz,v⟩ := b
  exact p.moves.cancel ho u (p.moves.zero_unique hz ho ▸ v)

theorem mirror_reverse (a : Opposite Q e f x y) : Opposite Q e f y x := by
  obtain ⟨_,ho,g⟩ := a
  exact ⟨_,ho,p.moves.commute ho g⟩

theorem mirror_form (b : Bool) (rh : Radial Q e h) :
    ∃ u t, Projective.form Q e b u e t ∧ Opposite Q e f h t := by
  obtain ⟨_,ho⟩ := p.incidence.origin
  obtain ⟨_,a⟩ := p.moves.solve ho rh (zero_axis ho)
  obtain ⟨_,_,g⟩ := chart_form p b (((p.moves.vertical ho).mpr a).axes.2.1)
  exact ⟨_,_,g,_,ho,a⟩

#print axioms Reflects
#print axioms Samples
#print axioms Survey

#print axioms mirror_value
#print axioms mirror_reverse
#print axioms mirror_form
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
