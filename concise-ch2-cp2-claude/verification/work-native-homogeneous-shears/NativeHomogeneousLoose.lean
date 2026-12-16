import NativeHomogeneousBase

/-! The returning motion omits the contact label. A pivot row that cannot be empty
still supplies a spine. If the pivot row is empty, the sections and
exchange alone force every point to be the origin. -/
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


def LoosePlane (Q : X → X → Prop) (e f o : X) :=
  Origin Q o ∧ (∀ {x y}, Q x y → Q y x) ∧ Thin Q ∧ TwoSections Q e f o ∧
    ExchangeAxes Q e f ∧ Sweep Q e ∧
    ∃ M r, AlongPencil Q f M ∧ M o e ∧ M r o

theorem LoosePlane.spine (g : LoosePlane Q e f o) (ne : ¬ Origin Q e) :
    Spine Q e f o := by
  obtain ⟨ho,sy,thin,sec,ax,sweep,M,r,m,start,last⟩ := g
  obtain ⟨_,b,ef,_⟩ := id ax
  have nf : ¬ Origin Q f := fun h => ne ((b.origin ef).mpr h)
  have read := section_resolve ho ne nf sec ax
  have rot := slice_rotation ho sy ax ne (m.stays start) read thin sweep
  exact offset_spine ⟨ho,fun _ t => sy t,ax,rot,read⟩ ne ⟨M,r,m,start,last⟩

theorem LoosePlane.collapse (g : LoosePlane Q e f o) (he : Origin Q e) (x : X) :
    x=o := by
  obtain ⟨ho,_,_,sec,⟨_,d,ef,_⟩,_⟩ := g
  have hf := (d.origin ef).mp he
  have hx : Origin Q x := fun y =>
    sec.2.2 x y (swap_radial (zero_axis he)) (swap_radial (zero_axis hf))
  have same (k : X) : Same Q k o x :=
    fun y _ => ⟨fun h => (ho y h).elim,fun h => (hx y h).elim⟩
  exact (sec.2.1 x (same f)).1 (same e)

theorem loose_of_plane (g : PlaneTests Q e f o) : LoosePlane Q e f o := by
  obtain ⟨ho,sy,thin,sec,ax,sweep,M,r,m,start,last,_⟩ := g
  exact ⟨ho,sy,thin,sec,ax,sweep,M,r,m,start,last⟩

#print axioms LoosePlane
#print axioms LoosePlane.spine
#print axioms LoosePlane.collapse
#print axioms loose_of_plane
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
