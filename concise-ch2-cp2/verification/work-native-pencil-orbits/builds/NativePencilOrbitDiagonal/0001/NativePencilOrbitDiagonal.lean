import NativePencilOrbitAxes
import NativePencilOrbitFourSeparation

/-! The diagonal compares both marks equally. A horizontal slide fixing the unit in the first pencil must fix the origin there, and conversely. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem Spine.diagonal (ck : Corner Q e f k) :
    ¬ Origin Q k ∧ Same Q k e f ∧ Generation.Separates Q f k := by
  obtain ⟨_,g,ef,_,fix⟩ := p.exchange
  have nk : ¬ Origin Q k := fun hz => p.live
    (link (fun t _ => ⟨fun h => (p.origin _ h).elim,fun h => (hz _ h).elim⟩) (flip ck.1))
  have off : ¬ Aligned Q f k :=
    fun r => p.live (link ((p.vertical _).mpr r) (flip ck.1))
  exact ⟨nk,fun t rt => g.edge ef (fix ck rt),p.separates p.upright nk off⟩

theorem Spine.slide_check (m : Slide Q f M) (oa : M o a) (ex : M e x) :
    Same Q e o a ↔ Same Q e e x := by
  obtain ⟨k,ck⟩ := p.corner
  obtain ⟨nk,diag,sep⟩ := p.diagonal ck
  obtain ⟨z,fz⟩ := m.total f
  have exchange := (m.compare nk ex fz).mp diag
  have step := (m.compare p.unit oa fz).mp p.high
  constructor
  · intro za
    have rows := p.separate (link (flip p.high) (link za step)) (m.along fz)
    have q := link diag (link (fun t _ => rows t) (flip exchange))
    exact fun t _ => sep (m.along ex) q t
  · intro u
    have rows := p.separate u (m.along ex)
    have q := link (flip diag) (link (fun t _ => rows t) exchange)
    exact link p.high (link (fun t _ => sep (m.along fz) q t) (flip step))

theorem Spine.split (ra : Radial Q e a) : Origin Q a ∨ ¬ Origin Q a := by
  obtain ⟨_,m,oa⟩ := p.axis_slide ra
  obtain ⟨x,ex⟩ := m.total e
  have rx := (p.low _).mpr (link ((p.low _).mp (.inl rfl)) (m.along ex))
  rcases rx with eq|apart
  · have s := (p.slide_check m oa ex).mpr (eq ▸ (ident : Same Q e e e))
    exact .inl ((p.silent ra s).symm ▸ p.origin)
  · right
    intro hz
    obtain rfl := p.pin hz
    have eq := (p.slide_check m oa ex).mp ident
    exact p.live fun t rt =>
      ⟨fun h => (p.origin t h).elim,fun h => (apart ⟨_,h,(eq _ rt).mp h⟩).elim⟩

#print axioms Spine.diagonal
#print axioms Spine.slide_check
#print axioms Spine.split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
