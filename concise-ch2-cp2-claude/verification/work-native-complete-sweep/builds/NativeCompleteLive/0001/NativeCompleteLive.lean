import NativeCompleteEntry
import NativeCompleteSite
import NativeCompleteStop

/-! Reproduction for an arbitrary stopping predicate. Derive the movements from an occupied comparison, before any specific measurements are used. -/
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

def Evolve (Q : X → X → Prop) (e f o : X) (B : X → Prop) (x y z : X) :=
  ∃ h t b, ShiftEntry Q e f o e e h ∧ B t ∧ ShiftEntry Q e f o x y b ∧
    PanelTrack Q e f o b h z t

def KeepsOutput (K : X → X → X → Prop) (e f o : X) (B : X → Prop) :=
  let L := Evolve (KernelEdges K) e f o B
  BareSite K e f o ∧ Populated L ∧ ∀ x y z, L x y z → K x y z

def Regenerate (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  Evolve Q e f o (Exhaustion Q e f o)

theorem KeepsOutput.base (g : KeepsOutput K e f o B) : LoosePlane (KernelEdges K) e f o := by
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,m,me,_⟩,_⟩ := g.2.1
  exact bare_loose g.1 m me

theorem KeepsOutput.spine (g : KeepsOutput K e f o B) : Spine (KernelEdges K) e f o := by
  apply g.base.spine
  intro he
  have all := g.base.collapse he
  obtain ⟨x,y,z,k⟩ := g.2.1
  have h := g.2.2 x y z k
  have row : ConstantRow K o o := by
    have l : K o o o := all z ▸ (all y ▸ (all x ▸ h))
    intro w
    exact (all w).symm ▸ l
  exact g.base.1 o ⟨o,o,row o,row⟩

theorem KeepsOutput.positive (g : KeepsOutput K e f o B)
    (v : ShiftEntry (KernelEdges K) e f o e e h) (s : B t)
    (r : PanelTrack (KernelEdges K) e f o b h z t) :
    PositiveTrack (KernelEdges K) e f o h t := by
  rcases r.last with init|⟨_,w,prev,_,step⟩
  · have row (x : X) : ConstantRow K x e := by
      intro y
      obtain ⟨a,j⟩ := entry_total g.spine x y
      exact g.2.2 x y e ⟨h,e,a,v,init.2 ▸ s,j,.start⟩
    exact (g.base.1 e ⟨e,e,row o e,row e⟩).elim
  exact ⟨w,prev (fun _ y => PanelTrack (KernelEdges K) e f o h h y y)
    .start (fun _ _ _ _ p _ m => p.step m m),step⟩

#print axioms Evolve
#print axioms KeepsOutput
#print axioms Regenerate
#print axioms KeepsOutput.base
#print axioms KeepsOutput.spine
#print axioms KeepsOutput.positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
