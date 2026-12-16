import NativeAreaUnique

/-! Clear the two endpoint denominators in one column. This uses no order, limits or powers. -/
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

/-- x = h b, x + t d = s B, B = b + r, s = h + t l.
Thus s r = t z exactly when d = l b + z, provided t is nonzero. -/
theorem chord_column {B D R T J : X} (nt : ¬ Origin Q t)
    (hb : Times Q e f h b x) (td : Times Q e f t d D) (xD : Plus Q e f x D u)
    (sB : Times Q e f s B u) (br : Plus Q e f b r B)
    (tl : Times Q e f t l T) (hT : Plus Q e f h T s)
    (lb : Times Q e f l b q) (tz : Times Q e f t z J) (sr : Times Q e f s r R) :
    R=J ↔ Plus Q e f q z d := by
  obtain ⟨no,m,g,j⟩ := p.toPanel
  obtain ⟨_,ho⟩ := g.origin
  have rt : Radial Q e t := by obtain ⟨_,_,c,_⟩ := td; exact c.1
  have rb := ((m.vertical ho).mpr br).axes.1
  obtain ⟨_,sb⟩ := m.product_exists g j hT.1 rb
  obtain ⟨_,Tb⟩ := m.product_exists g j (product_axis tl) rb
  obtain ⟨_,tq⟩ := m.product_exists g j rt (product_axis lb)
  obtain rfl := m.mul_assoc g j no tl lb Tb tq
  have first := m.right_dist g j no hT hb Tb sb
  have last := m.left_dist g j no br sb sr sB
  constructor
  · rintro rfl
    have rz : Radial Q e z := by obtain ⟨_,_,_,c,_⟩ := tz; exact c.2.1
    obtain ⟨_,add⟩ := m.sum_exists ho (product_axis lb) rz
    obtain ⟨_,ta⟩ := m.product_exists g j rt add.1
    have dist := m.left_dist g j no add tq tz ta
    have eq := m.cancel ho (m.regroup g j no first dist last) xD
    exact cancel_factor (m.full_rays g j) nt (eq ▸ ta : Times Q e f t _ D) td ▸ add
  · intro step
    exact m.cancel ho last (Gap.ungroup p first (m.left_dist g j no step tq tz td) xD)

#print axioms chord_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
