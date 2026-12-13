import NativeWholeSteps
import NativeWholeProjection
import NativeWholeExchange

/-! Reachability by reversals and disappearance of all row movement force the perpendicular return. -/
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

def ReturnTo (Q : X → X → Prop) (G : (X → X → Prop) → Prop) (e f o t : X) :=
  ∃ u, CompleteRead Q G (BackProjection Q e f o) e o t u ∧ SameRow Q u e

theorem inspect_pair (p : Spine Q e f o) (nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (rx : Reach (ProbeSymmetry Q) e x) (ry : Reach (ProbeSymmetry Q) e y)
    (r : Same Q x o y) (l : A o x t v) (k : A x y v u) :
    CompleteRead Q (ProbeSymmetry Q) A e o t u := by
  have first : Inspect Q (ProbeSymmetry Q) A e o t (Stabilize (ProbeSymmetry Q) x) x v :=
    Inspect.start.take rx (full_reversal p x) l
  exact ⟨_,_,first.take ry ((reversible_iff p nx ny).mpr r) k,two_still p nx ny r⟩

theorem probe_walk (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f) :
    CompleteRead Q (ProbeSymmetry Q) A e o t u ↔ FullWalk Q (Normal Q) A o t u := by
  refine Iff.trans ?_ (full_walk_iff p (fun _ n => normal_live p n)).symm
  refine ⟨observed_pair p a,?_⟩
  rintro ⟨_,_,_,nx,ny,r,l,k⟩
  exact inspect_pair p (normal_live p nx) (normal_live p ny)
    (normal_probe p a c nx) (normal_probe p a c ny) r l k

theorem return_to_iff (p : Spine Q e f o) (a : Anchor Q e) :
    ReturnTo Q (ProbeSymmetry Q) e f o t ↔ Exhaustion Q e f o t := by
  constructor
  · rintro ⟨u,w,eq⟩
    obtain ⟨x,y,v,nx,ny,r,l,k⟩ := observed_pair p a w
    obtain ⟨_,_,_,_,_,_,_,_,ru,_⟩ := id k
    have same : u=e := p.axis_unique ru (.inl rfl) (fun z _ => eq z)
    exact (full_walk_iff p (fun _ b => normal_live p b)).mpr ⟨x,y,v,nx,ny,r,l,same ▸ k⟩
  intro g
  obtain ⟨_,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  obtain ⟨v,w,l,k,b⟩ := (exhaustion_factors p a two).mp g
  obtain ⟨ne,nf,r⟩ := normal_axes p a
  obtain ⟨M,m,ef,_⟩ := probe_exchange p
  exact ⟨e,inspect_pair p p.unit (normal_live p nf) (probe_reflexive Q e) ⟨M,m,ef⟩ r
    ((start_projection p a two ne).mpr l)
    ((normal_projection p a two ne nf r).mpr ⟨w,k,b⟩),fun _ => Iff.rfl⟩

#print axioms ReturnTo
#print axioms inspect_pair
#print axioms probe_walk
#print axioms return_to_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
