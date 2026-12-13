import NativeCompleteMotions

/-! The incidence hypotheses needed before the slide is recovered. -/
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

variable {M N D : X → X → Prop}

def BareSite (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  Origin Q o ∧ (∀ x y, Radial Q e x → Q x y → Q y x) ∧ TwoSections Q e f o ∧
    ExchangeAxes Q e f ∧ ∀ x, ∃ D y, Transport K D ∧ D x y ∧ Radial Q e y ∧
      ∀ z, D z y → ¬ x≠z

theorem bare_loose (g : BareSite K e f o) (m : Slide (KernelEdges K) f M)
    (start : M o e) : LoosePlane (KernelEdges K) e f o := by
  obtain ⟨ho,rev,sec,ax,move⟩ := g
  have into : MovesInto (KernelEdges K) K e := by
    intro x
    obtain ⟨_,_,t,h⟩ := move x
    exact ⟨_,_,t,t.bridge,h⟩
  obtain ⟨_,back⟩ := m.onto o
  refine ⟨ho,?_,motion_thin ho sec ax into,sec,ax,motion_sweep into,
    M,_,slide_relation m,start,back⟩
  intro x y hit
  obtain ⟨_,_,_,b,xu,ru,_⟩ := into x
  obtain ⟨_,yv⟩ := b.left y
  exact (b.edge yv xu).mpr (rev _ _ ru ((b.edge xu yv).mp hit))

theorem datum_site (d : Datum K e f o) : BareSite K e f o :=
  ⟨d.spine.origin,fun _ _ => d.spine.reverse,two_sections d.spine,d.spine.exchange,d.1.2.2.2.2⟩

#print axioms BareSite
#print axioms bare_loose
#print axioms datum_site
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
