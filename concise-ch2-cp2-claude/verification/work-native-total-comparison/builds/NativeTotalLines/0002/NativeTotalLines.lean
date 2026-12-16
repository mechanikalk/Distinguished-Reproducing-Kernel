import NativeTotalBasis
import NativeTotalTransfer

/-! Move a line to the unit, act there, then pull back. A swap stable under paired changes fixes the entire diagonal once joint readings agree. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem Trial.move (p : Trial K e f o) (ne : ¬ Origin (Links K) e)
    (nx : ¬ Origin (Links K) x) (a : Aligned (Links K) x y) :
    y=o ∨ Partner K x y := by
  obtain ⟨i,⟨_,t,u⟩,r⟩ := p.2.2.2.1 x
  have d := Transport.links t
  have g := p.2.2.1
  have ni : ¬ Origin (Links K) i := fun z => nx ((d.origin u).mpr z)
  obtain ⟨j,v⟩ := t.1 y
  rcases g.1 i r with h|⟨_,_,m,b⟩
  · exact (ni (h.symm ▸ p.2.1)).elim
  have l := total_on_axis m b (four_aligned d u v a)
  rcases g.1 j l with h|k
  · exact .inl (g.pin ne ((d.origin v).mpr (h.symm ▸ p.2.1)))
  exact .inr (total_orbit_transfer t u v ⟨_,_,m,b⟩ k)

theorem Trial.exchange (p : Trial K e f o) (ne : ¬ Origin (Links K) e)
    (lo : Same (Links K) f o e)
    (joint : ∀ x y, Same (Links K) e x y → Same (Links K) f x y → SameRow (Links K) x y) :
    ExchangeAxes (Links K) e f := by
  obtain ⟨_,t,ef,fe,stable⟩ := p.2.2.2.2
  have d := Transport.links t
  refine ⟨_,saturate_bridge (fun h => links_swap h) d,⟨_,ef,fun _ => Iff.rfl⟩,
    ⟨_,fe,fun _ => Iff.rfl⟩,?_⟩
  intro k x c rx
  obtain ⟨j,kj⟩ := d.left k
  have cj := d.corner ef fe kj c
  have row := joint k j (link (flip c.1) cj.2) (link (flip c.2) cj.1)
  have nk : ¬ Origin (Links K) k := by
    intro z
    have eq : Same (Links K) e k o := fun y _ =>
      ⟨fun h => (z y h).elim,fun h => (p.2.1 y h).elim⟩
    have r := joint e o (link c.1 eq) (flip lo)
    exact ne fun y h => p.2.1 y ((r y).mp h)
  obtain ⟨y,xy⟩ := t.1 x
  refine ⟨y,xy,?_⟩
  rcases p.move ne nk (y:=x) ⟨_,rx,fun _ => Iff.rfl⟩ with h|v
  · subst x
    have r := p.2.2.1.pin ne ((d.origin xy).mp p.2.1)
    exact r.symm ▸ (show SameRow (Links K) o o from fun _ => Iff.rfl)
  exact fun z => (stable k j x y nk kj row v xy z).symm

theorem Trial.sweep (p : Trial K e f o) (ne : ¬ Origin (Links K) e)
    (m : Slide (Links K) f M) (me : M o e) (x : X) :
    ∃ D y, Bridge (Links K) (Links K) D ∧ D x y ∧ Same (Links K) f o y := by
  obtain ⟨_,⟨_,t,xy⟩,v⟩ := p.2.2.2.1 x
  obtain ⟨_,r,l⟩ := v
  exact ⟨_,_,Transport.links t,xy,link ((p.2.2.1.column ne p.2.1).low p.2.1 m me r) (fun t _ => l t)⟩

#print axioms Trial.move
#print axioms Trial.exchange
#print axioms Trial.sweep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
