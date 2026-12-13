import NativeDirectionDual

/-! On a normalized scalar ray, the chord to the unit reads one half
precisely at a point whose conjugate is its opposite. This test uses
neither a chosen quarter-turn nor a completion principle. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}
variable {h q : X} (p : ReciprocalPanel Q e f i)
include p

theorem shifted_norm (cj : Conjugate Q e f j k) (jk : Times Q e f j k e)
    (ej : Plus Q e f e j a) (ca : Conjugate Q e f a b) (ab : Times Q e f a b c)
    (two : Plus Q e f e e t) : c=t ↔ Opposite Q e f j k := by
  obtain ⟨_,m,r,_⟩ := p.toPanel
  obtain ⟨o,ho⟩ := r.origin
  have ek := (m.conj_plus r (m.conj_unit r) cj ca).mp ej
  obtain ⟨s,add⟩ := m.sum_exists ho cj.1 cj.2.1
  obtain ⟨w,es⟩ := m.sum_exists ho (.inl rfl) add.1
  have endSum := Gap.expand p ej ek add jk ab es
  constructor
  · rintro rfl
    have we := m.cancel ho (m.commute ho endSum) two
    have zero := m.cancel ho (we ▸ es : Plus Q e f e s e) (m.plus_zero (.inl rfl) ho)
    exact ⟨_,ho,zero ▸ add⟩
  · rintro ⟨_,hz,sub⟩
    have zero := m.single ho add sub
    have we := m.single ho es (m.plus_zero (.inl rfl) (zero.symm ▸ hz))
    exact m.single ho (we ▸ endSum) two

theorem half_division (tt : Times Q e f t t d) (th : Times Q e f t h e)
    (dr : Times Q e f d r e) (cr : Times Q e f c r s) : s=h ↔ c=t := by
  obtain ⟨hb,m,g,u⟩ := p.toPanel
  have rt : Radial Q e t := by obtain ⟨_,_,k,_⟩ := tt; exact k.1
  have rh : Radial Q e h := by obtain ⟨_,_,_,k,_⟩ := th; exact k.2.1
  obtain ⟨_,prod⟩ := m.product_exists g u (product_axis tt) rh
  have dh : Times Q e f d h t := (m.mul_assoc g u hb tt th prod (m.times_one g rt)) ▸ prod
  constructor
  · rintro rfl
    exact m.undo g u hb dr (p.drawing_comm cr) dh
  · rintro rfl
    exact (m.undo g u hb (p.drawing_comm dr) dh (p.drawing_comm cr)).symm

theorem chord_spread (rj : Radial Q e j) (unit : Pairing Q e f j j e)
    (two : Plus Q e f e e t) (th : Times Q e f t h e)
    (path : Metric Q e f true j e q s) : s=h ↔ Basis.Turning Q e f j := by
  obtain ⟨_,m,g,u⟩ := p.toPanel
  obtain ⟨o,ho⟩ := g.origin
  obtain ⟨k,cj,jk⟩ := phase_inverse p rj unit
  obtain ⟨d,⟨_,jj,_,ee,tt⟩,_,dr,_,⟨_,je,ej⟩,_,ca,_,ab,cr,_⟩ := path
  obtain rfl := m.form_unique g u jj (show SignedForm Q e f true j j t from ⟨_,unit,two⟩)
  obtain rfl := m.form_unique g u ee (show SignedForm Q e f true e e _ from ⟨_,m.unit_pairing g,two⟩)
  obtain rfl := m.pairing_unique g u je (Direction.pair_first p (m.on_axis rj ho))
  apply (half_division p tt th dr cr).trans
  apply (shifted_norm p cj jk ej ca ab two).trans
  constructor
  · intro neg
    have ref := reflection_of_opposite p cj neg
    have pj : ReciprocalPanel Q e f _ := ⟨⟨p.no_box,m,ref,u⟩,p.exchange⟩
    exact ⟨pj,Basis.turn_of_equal pj ⟨_,m.unit_pairing ref,unit⟩⟩
  · intro turn
    obtain ⟨_,star,opp,_⟩ := turn.imag_unit
    exact (g.functional m.grid g.origin m.make star cj) ▸ opp

#print axioms shifted_norm
#print axioms half_division
#print axioms chord_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
