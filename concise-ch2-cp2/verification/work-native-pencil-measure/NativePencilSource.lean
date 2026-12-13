import NativePencilPanels

/-! An occupied consequence supplies a slide before any of the arithmetic comparisons are invoked. -/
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

theorem consequence_slide (k : Consequence Q K e f o x y z) :
    ∃ M, Slide Q f M ∧ M o e := by
  refine k (fun _ _ _ => ∃ M, Slide Q f M ∧ M o e) ?_
  rintro _ _ _ ⟨_,_,_,⟨_,M,_,_,m,t,_⟩,_⟩
  exact ⟨M,m,t⟩

theorem PencilFixed.spine (g : PencilFixed K e f o) : Spine (Participation K) e f o := by
  obtain ⟨x,y,z,k⟩ := g.2.1
  obtain ⟨_,m,s⟩ := consequence_slide ((g.2.2 x y z).mp k)
  have w := pencil_weak g.1
  exact w.spine m s (w.active g.2.1 (fun _ _ => participate))

theorem PencilFixed.founded (g : PencilFixed K e f o) : Founded K e f o :=
  ⟨g.1,g.2.1,fun x y z => (g.2.2 x y z).trans (consequence_iff g.spine K x y z)⟩

theorem Founded.pencil (g : Founded K e f o) : PencilFixed K e f o :=
  ⟨g.1,g.2.1,fun x y z => (g.2.2 x y z).trans (consequence_iff g.expansion.spine K x y z).symm⟩

theorem pencil_founded : PencilFixed K e f o ↔ Founded K e f o :=
  ⟨PencilFixed.founded,Founded.pencil⟩

theorem pencil_datum : PencilFixed K e f o ↔ Datum K e f o :=
  pencil_founded.trans founded_iff

theorem pencil_least : PencilFixed K e f o ↔ Irredundant (Participation K) K e f o :=
  pencil_founded.trans founded_irredundant

theorem PencilFixed.necessary (g : PencilFixed K e f o) :
    Agree K (Necessary (Participation K) e f o) :=
  minimal_is_least (irredundant_iff.mp (pencil_least.mp g))

#print axioms consequence_slide
#print axioms PencilFixed.spine
#print axioms PencilFixed.founded
#print axioms Founded.pencil
#print axioms pencil_founded
#print axioms pencil_datum
#print axioms pencil_least
#print axioms PencilFixed.necessary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
