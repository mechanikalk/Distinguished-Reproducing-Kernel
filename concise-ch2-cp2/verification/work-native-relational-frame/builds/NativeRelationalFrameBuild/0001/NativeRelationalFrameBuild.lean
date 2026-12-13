import NativeRelationalFrameRetention
import NativeRelationalFrameIncidence

/-! Construct the response from a binary incidence relation. The normalization witness can occur anywhere in the table. -/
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

def Build (Q : X → X → Prop) (e f o : X) :=
  Walk (Mask Q e o) e f o

def Shared (Q : X → X → Prop) (e f o : X) :=
  ∃ x y, Q x y ∧ Build Q e f o x y o

variable (p : Spine Q e f o)
include p

theorem has_edge (v : Shared Q e f o) : ∃ x, Q e x := by
  obtain ⟨x,y,h,_⟩ := v
  obtain ⟨_,_,g,_⟩ := pair_value p x y
  exact ⟨_,(pair_hit p g).mp h⟩

theorem shared_overlap :
    Shared Q e f o ↔ Overlap (Mask Q e o) e f o :=
  exists_congr fun x => exists_congr fun y => and_congr (mask_edges p x y) Iff.rfl

theorem shared_iff : Shared Q e f o ↔ Anchor Q e := by
  constructor
  · intro v
    exact anchor_under (mask_edges p).reverse
      (shared_anchor (incidence_frame p (has_edge p v)) ((shared_overlap p).mp v))
  · intro a
    obtain ⟨_,_,_,_,_,k⟩ := id a
    have d := incidence_frame p ⟨_,p.symmetric k⟩
    exact (shared_overlap p).mpr ((overlap_iff d).mpr (anchor_under (mask_edges p) a))

variable (v : Shared Q e f o)
include v

theorem build_edges : Equivalent Q (KernelEdges (Build Q e f o)) := by
  have d := incidence_frame p (has_edge p v)
  have h := (reflects_iff d).mp ((overlap_reflects d).mp ((shared_overlap p).mp v))
  exact fun x y => (mask_edges p x y).trans (h x y)

theorem build_dual : Agree (Build Q e f o) (Dual Q e true) :=
  fun x y z => (overlap_agrees (incidence_frame p (has_edge p v)) ((shared_overlap p).mp v)
    x y z).trans ((mask_edges p).dual e true x y z).symm

theorem build_spine : Spine (KernelEdges (Build Q e f o)) e f o :=
  spine_under (build_edges p v) p

theorem build_anchor : Anchor (KernelEdges (Build Q e f o)) e :=
  anchor_under (build_edges p v) ((shared_iff p).mp v)

theorem build_labels :
    Agree (Build Q e f o) (Dual (KernelEdges (Build Q e f o)) e true) :=
  fun x y z => (build_dual p v x y z).trans ((build_edges p v).dual e true x y z)

#print axioms Build
#print axioms Shared
#print axioms has_edge
#print axioms shared_overlap
#print axioms shared_iff
#print axioms build_edges
#print axioms build_dual
#print axioms build_spine
#print axioms build_anchor
#print axioms build_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
