import NativeRelationalFrameCoarse
import NativeRelationalFrameSpine
import NativeRelationalFrameMaskFrame

/-! A table which reproduces its own labels determines the calibration of the incidence geometry. Only geometric transport has been used so far. Label-preserving transport on the original table follows after calibration. -/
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

theorem spine_fixed (p : Spine (KernelEdges K) e f o) (u : ∃ x, KernelEdges K e x)
    (r : Reach K e o) (v : Agree K (Walk K e f o)) : Datum K e f o := by
  have m := mask_frame p r u
  have g := mask_edges p
  have k : Agree K (Walk (Mask (KernelEdges K) e o) e f o) :=
    fun x y z => (v x y z).trans (walk_change p m g r x y z)
  have l : Reflects (Mask (KernelEdges K) e o) e f o :=
    fun x _ h => (g x e).mp ((k.edges x e).mpr h)
  have a := reflecting_anchor m l
  have d : Agree K (Dual (KernelEdges K) e true) :=
    fun x y z => (k x y z).trans ((walk_scan m a x y z).trans
      ((scan_under g e x y z).symm.trans (scan_dual p x y z)))
  have b := anchor_under g.reverse a
  exact datum_iff.mpr ⟨p,b,paired_comm p b r d,d⟩

theorem Generates.datum (d : Generates K e f o) : Datum K e f o :=
  spine_fixed d.trace.spine d.edge d.trace.reach d.returned

theorem Generates.frame (d : Generates K e f o) : Frame K e f o :=
  datum_frame d.datum

theorem identified (d : Datum K e f o) : Identifies K e o := by
  have m := datum_sound d
  exact ⟨m.row,fun _ => m.constant,fun y h => d.spine.origin y ⟨_,_,h,m.row⟩⟩

theorem hits_datum (d : Datum K e f o) : ReciprocalHits K e o := by
  have i := identified d
  obtain ⟨a,_,h⟩ := (datum_frame d).meeting
  exact ⟨⟨a,(i.edges _ _).mp h⟩,
    fun x y h => (i.edges _ _).mp (d.spine.symmetric ((i.edges _ _).mpr h))⟩

theorem generates_iff : Generates K e f o ↔ Datum K e f o :=
  ⟨Generates.datum,fun d => ⟨identified d,hits_datum d,fun x => d.2.1 x e,
    recognized (datum_frame d),detects_spine d.spine,d.spine.exchange,d.spine.orbits,
    (fixed_datum.mpr d).2⟩⟩

theorem generates_fixed : Generates K e f o ↔ Fixed K e f o :=
  generates_iff.trans fixed_datum.symm

#print axioms spine_fixed
#print axioms Generates.datum
#print axioms Generates.frame
#print axioms identified
#print axioms hits_datum
#print axioms generates_iff
#print axioms generates_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
