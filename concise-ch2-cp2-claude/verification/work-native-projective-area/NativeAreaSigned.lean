import NativeAreaVolume

/-! Replacing the first input by its opposite reverses the pairing.
The other sign uses the reciprocal of this volume, with zero mapped
to zero by the reciprocal graph. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction
open NativeIncidenceDiagram (Volume SignedVolume)
open NativeIncidencePlane (Origin Plus AddPoint Reciprocal)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z w : X} {A : X → X → X → Prop}

theorem volume_opposite_shift (p : ReciprocalPanel Q e f i)
    (ho : Origin Q o) (op : AddPoint Q e f x w o) (y z : X) :
    NativeIncidenceDiagram.Shift Q e f w y z ↔ Projective.form Q e false x y z := by
  obtain ⟨hb,g,r,s⟩ := p.toPanel
  apply Iff.trans _ (p.form_iff false x y z).symm
  constructor
  · rintro ⟨_,wy,shift⟩
    obtain ⟨_,xy⟩ := g.pairing_exists r s x y
    have neg := g.gram_add r s hb op xy wy (p.zero_pair ho y)
    exact ⟨_,xy,g.regroup r s hb neg (g.commute ho shift)
      (g.commute ho (g.plus_zero (.inl rfl) ho))⟩
  · rintro ⟨a,xy,sub⟩
    change Plus Q e f a z e at sub
    obtain ⟨_,wy⟩ := g.pairing_exists r s w y
    have neg := g.gram_add r s hb op xy wy (p.zero_pair ho y)
    have rz := ((g.vertical ho).mpr sub).axes.2.1
    exact ⟨_,wy,g.commute ho (g.regroup r s hb (g.commute ho neg) sub
      (g.commute ho (g.plus_zero rz ho)))⟩

theorem signed_volume (p : ReciprocalPanel Q e f i) (b : Bool) :
    Agree (SignedVolume Q e f b) (Dual Q e b) := by
  intro x y z
  cases b with
  | true =>
    exact (volume_iff p x y z).trans (exists_congr fun a =>
      and_congr (p.form_iff true x y a).symm Iff.rfl)
  | false =>
    have recip (d : X) : Reciprocal Q e f d z ↔
        (Origin Q d ∧ Origin Q z) ∨ Projective.inverse Q e d z :=
      or_congr Iff.rfl (p.inverse_iff _ _).symm
    constructor
    · rintro ⟨o,ho,w,op,d,vol,inv⟩
      obtain ⟨a,shift,cube⟩ := (volume_iff p w y d).mp vol
      exact ⟨a,(volume_opposite_shift p ho op y a).mp shift,d,cube,(recip d).mp inv⟩
    · rintro ⟨a,form,d,cube,inv⟩
      obtain ⟨o,ho⟩ := p.reflection.origin
      obtain ⟨w,op⟩ := p.moves.point_solve p.reflection x o
      exact ⟨o,ho,w,op,d,(volume_iff p w y d).mpr
        ⟨a,(volume_opposite_shift p ho op y a).mpr form,cube⟩,(recip d).mpr inv⟩

theorem signed_volume_channel (m : Mobile Q e f i) (ch : Flow.Channel Q e A) (b : Bool) :
    Agree (SignedVolume Q e f b) (Flow.Signed A b) :=
  fun x y z => (signed_volume m.panel b x y z).trans
    ((m.read ch).arithmetic.signed b x y z).symm

#print axioms volume_opposite_shift
#print axioms signed_volume
#print axioms signed_volume_channel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
