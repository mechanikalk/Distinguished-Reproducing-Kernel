import NativeRelationalFrameSilence

/-! A response can recover the full compact datum without the initial table already carrying the answers. The derivation needs no assumed table frame. -/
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

def Responds (K : X → X → X → Prop) (e f o : X) :=
  Trace K e f o ∧ Overlap K e f o ∧ DetectsZero (Walk K e f o) e o

def Matches (K L : X → X → X → Prop) (e f o : X) :=
  Datum L e f o ∧ Equivalent (KernelEdges K) (KernelEdges L)

theorem common_incidence (p : Spine (KernelEdges K) e f o) (v : Overlap K e f o) :
    ∃ x, KernelEdges K e x := by
  obtain ⟨x,y,h,_⟩ := v
  obtain ⟨_,_,j,_⟩ := pair_value p x y
  exact ⟨_,(pair_hit p j).mp h⟩

theorem traced_contact (p : Spine (KernelEdges K) e f o) (r : Reach K e o)
    (v : Overlap K e f o) :
    Anchor (KernelEdges K) e ∧ Agree (Walk K e f o) (Dual (KernelEdges K) e true) := by
  have d := mask_frame p r (common_incidence p v)
  have g := mask_edges p
  have k := walk_change p d g r
  obtain ⟨x,y,q,h⟩ := v
  have u : Overlap (Mask (KernelEdges K) e o) e f o :=
    ⟨_,_,(g _ _).mp q,(k _ _ _).mp h⟩
  exact ⟨anchor_under g.reverse (shared_anchor d u),fun x y z =>
    (k x y z).trans ((overlap_agrees d u x y z).trans (g.dual e true x y z).symm)⟩

theorem Responds.anchor (d : Responds K e f o) : Anchor (KernelEdges K) e :=
  (traced_contact d.1.spine d.1.reach d.2.1).1

theorem Responds.edges (d : Responds K e f o) :
    Equivalent (KernelEdges K) (KernelEdges (Walk K e f o)) := by
  have p := d.1.spine
  have t := (traced_contact p d.1.reach d.2.1).2
  have s : Agree (Walk K e f o) (Scan (KernelEdges K) e) :=
    fun x y z => (t x y z).trans (scan_dual p x y z).symm
  exact fun x y => (scan_edges p d.anchor x y).trans (s.edges x y).symm

theorem Responds.datum (d : Responds K e f o) : Datum (Walk K e f o) e f o := by
  have k := (traced_contact d.1.spine d.1.reach d.2.1).2
  exact detects_datum (spine_under d.edges d.1.spine)
    (fun x y z => (k x y z).trans (d.edges.dual e true x y z)) d.2.2

theorem Responds.matches (d : Responds K e f o) : Matches K (Walk K e f o) e f o :=
  ⟨d.datum,d.edges⟩

theorem Responds.survives (d : Responds K e f o) : Survives K (Walk K e f o) o :=
  fun _ _ => lift_action d.datum d.edges.reverse

theorem Responds.returns (d : Responds K e f o) :
    Generates (Walk K e f o) e f o :=
  generates_iff.mpr d.datum

theorem Responds.exact (d : Responds K e f o) :
    Agree K (Walk K e f o) ↔ Datum K e f o :=
  ⟨spine_fixed d.1.spine (common_incidence d.1.spine d.2.1) d.1.reach,
    fun t => (fixed_datum.mpr t).2⟩

#print axioms Responds
#print axioms Matches
#print axioms common_incidence
#print axioms traced_contact
#print axioms Responds.anchor
#print axioms Responds.edges
#print axioms Responds.datum
#print axioms Responds.matches
#print axioms Responds.survives
#print axioms Responds.returns
#print axioms Responds.exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
