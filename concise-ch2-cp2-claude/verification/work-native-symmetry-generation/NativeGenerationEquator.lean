import NativeGenerationCircle
import NativeGenerationDiameter

/-! Five equal entries and a single contact suffice. The line containing
the new point is a consequence. The four points are the origin, unit,
opposite and one of the two possible images of the unit. -/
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

def Equator (A : X → X → X → Prop) (j : X) :=
  ∃ o e v h, Origin (Flow.Contact A) o ∧ Flow.UnitMark A e ∧ Flow.Contact A v e ∧
    A o e h ∧ A o v h ∧ A o j h ∧ A j e h ∧ A j v h

theorem antipode (p : ReciprocalPanel Q e f i) :
    ∃ v, Pairing Q e f v v e ∧ Q v e := by
  obtain ⟨_,l,g,_⟩ := p.toPanel
  obtain ⟨o,ho⟩ := g.origin
  obtain ⟨v,add⟩ := l.solve ho (show Radial Q e e from .inl rfl) (zero_axis ho)
  have neg : Opposite Q e f e v := ⟨o,ho,add⟩
  have rv := ((p.plus_iff _ _ _).mpr add).2.1
  obtain ⟨_,cv⟩ := l.conjugate_exists g rv
  have cn := (l.conj_opposite g (l.conj_unit g) cv).mp neg
  have nv : NormGraph Q e f v e :=
    ⟨_,cv,Direction.opposite_product p cn neg (l.one_times (.inl rfl))⟩
  exact ⟨v,Basis.radial_pair p ho nv,
    (p.toPanel.edge (Direction.pair_first p (l.on_axis rv ho))).mpr neg⟩

variable {h q : X} (m : Mobile Q e f i)
include m

theorem two_chords (ch : Flow.Channel Q e A) (ho : Origin Q o) (base : A o e h)
    (unit : A o v h) (hit : Q v e) (r : A o j h) (g : Grid Q e f a b j) :
    A j e h ∧ A j v h ↔ NormGraph Q e f a e ∧ ∃ u, Conjugate Q e f a u ∧ Opposite Q e f a u := by
  have p := m.panel
  have one := p.moves.unit_pairing p.reflection
  have vv := (unit_reading m ch ho base).mp unit
  have jj := (unit_reading m ch ho base).mp r
  obtain ⟨w,_,full,hh,tt,th,_⟩ := Direction.half m ho
  have entry : A o e w := ch.elim (fun a => (a _ _ _).mpr ⟨w,full⟩)
    (fun a => (a _ _ _).mpr ⟨w,full⟩)
  have eq := (Basis.reading_radius p ho ch entry base).mpr ⟨e,one,one⟩
  subst h
  obtain ⟨_,jv⟩ := p.moves.pairing_exists p.reflection p.projection j v
  have je := Direction.pair_first p g
  exact opposite_chords m ch ((p.plus_iff _ _ _).mp tt) ((p.inverse_iff _ _).mp th)
    ((p.plus_iff _ _ _).mp hh) jj one vv je jv (neg_pair p (diameter p vv hit) je jv)

theorem equator_iff (ch : Flow.Channel Q e A) : Equator A j ↔ Basis.Turning Q e f j := by
  have d := (m.read ch).decodes
  have p := m.panel
  constructor
  · rintro ⟨o,a,v,h,ho,u,hit,base,unit,r,c,k⟩
    obtain rfl := (d.unit a).mp u
    have z := (d.contact.origin o).mpr ho
    obtain ⟨_,_,g⟩ := m.tests.cover j
    have n := ((two_chords m ch z base unit ((d.contact _ _).mpr hit) r g).mp ⟨c,k⟩).1
    have eq := axis_of_first p g ((unit_reading m ch z base).mp r) n
    exact (triangle_at m ch z base).mp ⟨eq.symm ▸ g.1,r,c⟩
  · intro turn
    obtain ⟨o,ho⟩ := m.tests.origin
    obtain ⟨_,base⟩ := origin_value p m.bootstrap.clean ch o e
    obtain ⟨v,vv,hit⟩ := antipode p
    have unit := (unit_reading m ch ho base).mpr vv
    obtain ⟨rj,r,_⟩ := (triangle_at m ch ho base).mpr turn
    obtain ⟨_,cj,opp,inv⟩ := turn.imag_unit
    have n : NormGraph Q e f j e := ⟨_,cj,p.drawing_comm inv⟩
    exact ⟨_,_,_,_,(d.contact.origin o).mp ho,(d.unit _).mpr rfl,(d.contact _ _).mp hit,
      base,unit,r,(two_chords m ch ho base unit hit r (m.tests.axis ho rj)).mpr
        ⟨n,_,cj,opp⟩⟩

theorem equator_selection (ch : Flow.Channel Q e A) (b : Bool) (a : Agree K (Dual Q e b)) :
    Equator A j ↔ ∃ S, TableSelected K S ∧ S e j :=
  (equator_iff m ch).trans (Direction.turn_iff m.plane b a)

theorem reading_independent (a : Flow.Channel Q e A) (b : Flow.Channel Q e B) :
    Equator A j ↔ Triangle B j :=
  (equator_iff m a).trans (triangle_iff m b).symm

#print axioms antipode
#print axioms two_chords
#print axioms equator_iff
#print axioms equator_selection
#print axioms reading_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
