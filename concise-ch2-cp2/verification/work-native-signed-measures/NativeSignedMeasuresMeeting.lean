import NativeSignedMeasuresCoincidence

/-! For each pair of origin-fixing parallel motions, a coincidence away from the origin suffices to force commutation on every row. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def MeetCommute (Q : X → X → Prop) :=
  ∀ o, Origin Q o → ∀ M N, Generation.Parallel Q M → Generation.Parallel Q N →
    M o o → N o o → Meets Q (Chain M N) (Chain N M)

theorem chain_parallel (m : Generation.Parallel Q M) (n : Generation.Parallel Q N) :
    Generation.Parallel Q (Chain M N) :=
  parallel_join m (parallel_reverse n)

theorem meet_commute_iff (p : Spine Q e f o) : MeetCommute Q ↔ Commute Q := by
  constructor
  · intro h t ht M N m n mo no x a b u v ma nb mu nv
    obtain rfl := p.pin ht
    exact meet_all p (chain_parallel n m) (chain_parallel m n)
      ⟨_,no,mo⟩ ⟨_,mo,no⟩ (h _ ht N M n m no mo) ⟨b,nb,mu⟩ ⟨a,ma,nv⟩
  · intro h t ht M N m n mo no
    obtain ⟨a,ma⟩ := m.total e
    obtain ⟨b,nb⟩ := n.total e
    obtain ⟨u,nu⟩ := n.total a
    obtain ⟨v,mv⟩ := m.total b
    exact ⟨e,u,v,p.unit,⟨a,ma,nu⟩,⟨b,nb,mv⟩,h t ht N M n m no mo e b a u v nb ma nu mv⟩

#print axioms MeetCommute
#print axioms chain_parallel
#print axioms meet_commute_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
