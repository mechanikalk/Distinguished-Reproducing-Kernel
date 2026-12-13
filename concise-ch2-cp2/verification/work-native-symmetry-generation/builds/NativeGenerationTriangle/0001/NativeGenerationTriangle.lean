import NativeGenerationChord

/-! Three entries with one label on the unit line. No distinguished
imaginary unit, symmetry, power or named reading occurs in the test. -/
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

def Triangle (A : X → X → X → Prop) (j : X) :=
  ∃ o e h, Origin (Flow.Contact A) o ∧ Flow.UnitMark A e ∧
    Radial (Flow.Contact A) e j ∧ A o e h ∧ A o j h ∧ A j e h

variable {h q : X} (m : Mobile Q e f i)
include m

theorem channel_half (ch : Flow.Channel Q e A) (dbl : Plus Q e f h h e)
    (g : Metric Q e f true x y q s) : A x y h ↔ s=h := by
  have p := m.panel
  obtain ⟨_,ho⟩ := p.reflection.origin
  have sum := (p.normalized g).2.2
  obtain ⟨qu,sp⟩ := p.measurements.unique true x y q s ((p.metric_iff _ _ _ _ _).mpr g)
  rcases ch with first|second
  · apply ((first x y h).trans (qu h)).trans
    exact ⟨fun eq => p.moves.cancel ho (eq.symm ▸ sum) dbl,
      fun eq => (p.moves.cancel ho (eq ▸ p.moves.commute ho sum) dbl).symm⟩
  · exact (second x y h).trans ((sp h).trans ⟨Eq.symm,Eq.symm⟩)

theorem unit_reading (ch : Flow.Channel Q e A) (ho : Origin Q o) (base : A o e h) :
    A o j h ↔ Pairing Q e f j j e := by
  have p := m.panel
  have one := p.moves.unit_pairing p.reflection
  constructor
  · intro r
    obtain ⟨_,a,b⟩ := (Basis.reading_radius p ho ch base r).mp rfl
    exact p.moves.pairing_unique p.reflection p.projection a one ▸ b
  · intro unit
    obtain ⟨_,v⟩ := origin_value p m.bootstrap.clean ch o j
    exact ((Basis.reading_radius p ho ch base v).mpr ⟨e,one,unit⟩).symm ▸ v

theorem triangle_at (ch : Flow.Channel Q e A) (ho : Origin Q o) (base : A o e h) :
    Radial Q e j ∧ A o j h ∧ A j e h ↔ Basis.Turning Q e f j := by
  have p := m.panel
  obtain ⟨v,t,g,vv,tt,th,_⟩ := Direction.half m ho
  have entry : A o e v := ch.elim (fun k => (k _ _ _).mpr ⟨v,g⟩) (fun k => (k _ _ _).mpr ⟨v,g⟩)
  have one := p.moves.unit_pairing p.reflection
  obtain rfl := (Basis.reading_radius p ho ch entry base).mpr ⟨e,one,one⟩
  obtain ⟨_,_,path⟩ := Flow.available p m.bootstrap.clean j e
  have chord := (p.metric_iff _ _ _ _ _).mp path
  have test (rj : Radial Q e j) (unit : Pairing Q e f j j e) :=
    (channel_half m ch ((p.plus_iff _ _ _).mp vv) chord).trans
      (chord_spread p rj unit ((p.plus_iff _ _ _).mp tt) ((p.inverse_iff _ _).mp th) chord)
  constructor
  · rintro ⟨rj,r,c⟩
    exact (test rj ((unit_reading m ch ho base).mp r)).mp c
  · intro turn
    obtain ⟨_,cj,_,inv⟩ := turn.imag_unit
    have unit := Basis.radial_pair p ho (show NormGraph Q e f j e from ⟨_,cj,p.drawing_comm inv⟩)
    exact ⟨cj.1,(unit_reading m ch ho base).mpr unit,(test cj.1 unit).mpr turn⟩

theorem triangle_iff (ch : Flow.Channel Q e A) : Triangle A j ↔ Basis.Turning Q e f j := by
  have d := (m.read ch).decodes
  have g := d.contact
  constructor
  · rintro ⟨o,a,h,ho,u,rj,base,s,t⟩
    obtain rfl := (d.unit a).mp u
    exact (triangle_at m ch ((g.origin o).mpr ho) base).mp ⟨(g.radial _ _).mpr rj,s,t⟩
  · intro turn
    obtain ⟨o,ho⟩ := m.tests.origin
    obtain ⟨h,base⟩ := origin_value m.panel m.bootstrap.clean ch o e
    obtain ⟨rj,s,t⟩ := (triangle_at m ch ho base).mpr turn
    exact ⟨o,e,h,(g.origin o).mp ho,(d.unit _).mpr rfl,(g.radial _ _).mp rj,base,s,t⟩

theorem triangle_selection (ch : Flow.Channel Q e A) (b : Bool) (a : Agree K (Dual Q e b)) :
    Triangle A j ↔ ∃ S, TableSelected K S ∧ S e j :=
  (triangle_iff m ch).trans (Direction.turn_iff m.plane b a)

#print axioms channel_half
#print axioms unit_reading
#print axioms triangle_at
#print axioms triangle_iff
#print axioms triangle_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
