import NativeRelationalFrameMatching

/-! Binary incidence determines its own table of comparisons. Even faithful reading of the initial binary relation follows from the response tests. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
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

def Presents (Q : X → X → Prop) (e f o : X) :=
  Responds (Mask Q e o) e f o

def RealizesTable (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) :=
  Datum K e f o ∧ Equivalent Q (KernelEdges K)

theorem origin_mask (u : Origin (KernelEdges (Mask Q e o)) o)
    (h : KernelEdges (Mask Q e o) x y) : Q x y := by
  obtain ⟨z,w,k,t⟩ := h
  rcases k with g|⟨a,rfl⟩
  · exact g.1
  rcases a with a|a
  · exact (u x ⟨_,_,.inr ⟨.inr a,rfl⟩,t⟩).elim
  · exact (u y ⟨_,_,.inr ⟨.inr a,rfl⟩,t⟩).elim

theorem mask_returns (u : Origin (KernelEdges (Mask Q e o)) o)
    (n : ¬ Origin (KernelEdges (Mask Q e o)) e) :
    Equivalent Q (KernelEdges (Mask Q e o)) := by
  have ho : Origin Q o := by
    intro y h
    apply n
    intro z k
    have g := origin_mask u k
    obtain ⟨v,w,s,t⟩ := id k
    rcases s with ⟨_,rfl⟩|⟨a,rfl⟩
    · exact u y ⟨_,_,.inl ⟨h,rfl⟩,t⟩
    · exact a.elim (fun r => r _ g) (fun r => u z ⟨_,_,.inr ⟨.inr r,rfl⟩,t⟩)
  exact fun x y => ⟨fun h => ⟨o,e,.inl ⟨h,rfl⟩,fun _ => .inr ⟨.inl ho,rfl⟩⟩,origin_mask u⟩

theorem Presents.mask (d : Presents Q e f o) :
    Equivalent Q (KernelEdges (Mask Q e o)) :=
  mask_returns d.1.origin d.1.unit

theorem Presents.realizes (d : Presents Q e f o) :
    RealizesTable Q e f o (Build Q e f o) :=
  ⟨Responds.datum d,fun x y => (d.mask x y).trans (Responds.edges d x y)⟩

theorem RealizesTable.spine (h : RealizesTable Q e f o K) : Spine Q e f o :=
  spine_under h.2.reverse h.1.spine

theorem RealizesTable.anchor (h : RealizesTable Q e f o K) : Anchor Q e :=
  anchor_under h.2.reverse h.1.anchor

theorem RealizesTable.shared (h : RealizesTable Q e f o K) : Shared Q e f o :=
  (shared_iff h.spine).mpr h.anchor

theorem RealizesTable.matches (h : RealizesTable Q e f o K) :
    Matches (Mask Q e o) K e f o :=
  ⟨h.1,fun x y => (mask_edges h.spine x y).symm.trans (h.2 x y)⟩

theorem RealizesTable.presents (h : RealizesTable Q e f o K) : Presents Q e f o :=
  h.matches.responds (mask_orbit h.spine (has_edge h.spine h.shared))

theorem RealizesTable.exact (h : RealizesTable Q e f o K) : Agree K (Build Q e f o) :=
  h.matches.identify h.presents.realizes.matches

theorem presents_iff : Presents Q e f o ↔ ∃ K, RealizesTable Q e f o K :=
  ⟨fun h => ⟨_,h.realizes⟩,fun ⟨_,k⟩ => k.presents⟩

theorem presents_unique : Presents Q e f o ↔ ∃ K, RealizesTable Q e f o K ∧
    ∀ L, RealizesTable Q e f o L → Agree L K :=
  ⟨fun h => ⟨_,h.realizes,fun _ k => k.exact⟩,fun ⟨_,h,_⟩ => h.presents⟩

#print axioms Presents
#print axioms RealizesTable
#print axioms origin_mask
#print axioms mask_returns
#print axioms Presents.mask
#print axioms Presents.realizes
#print axioms RealizesTable.spine
#print axioms RealizesTable.anchor
#print axioms RealizesTable.shared
#print axioms RealizesTable.matches
#print axioms RealizesTable.presents
#print axioms RealizesTable.exact
#print axioms presents_iff
#print axioms presents_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
