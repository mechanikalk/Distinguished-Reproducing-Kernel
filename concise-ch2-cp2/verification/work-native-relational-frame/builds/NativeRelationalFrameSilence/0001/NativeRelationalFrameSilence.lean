import NativeRelationalFrameDensity
import NativeRelationalFrameOpposite
import NativeRelationalFrameBuild

/-! Silent points alone suffice to test for all missing symmetries in the recovered response. No double negation is removed from a motion witness. -/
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

theorem detects_dense (p : Spine (KernelEdges K) e f o)
    (g : Agree K (Dual (KernelEdges K) e true)) (s : DetectsZero K e o) : Dense K e o :=
  fun x rx nx miss => nx (s x rx (fun t j hit => miss (visible_of_dual p g rx j hit)))

theorem detects_datum (p : Spine (KernelEdges K) e f o)
    (g : Agree K (Dual (KernelEdges K) e true)) (s : DetectsZero K e o) : Datum K e f o :=
  have a := contact_anchor p g
  datum_iff.mpr ⟨p,a,dense_comm p a (detects_dense p g s) g,g⟩

theorem detected (d : Datum K e f o) : DetectsZero K e o :=
  detects_zero d.spine (recognized (datum_frame d))

theorem silence_iff (p : Spine (KernelEdges K) e f o)
    (g : Agree K (Dual (KernelEdges K) e true)) :
    DetectsZero K e o ↔ Reach K e o :=
  ⟨fun s => (datum_frame (detects_datum p g s)).reach,
    fun r => detected (datum_iff.mpr ⟨p,contact_anchor p g,paired_comm p (contact_anchor p g) r g,g⟩)⟩

theorem calibrated (d : Frame K e f o) (v : Overlap K e f o) :
    let J := Walk K e f o
    Spine (KernelEdges J) e f o ∧ Agree J (Dual (KernelEdges J) e true) := by
  have g := (reflects_iff d).mp ((overlap_reflects d).mp v)
  exact ⟨spine_under g d.spine,fun x y z => (overlap_agrees d v x y z).trans
    (g.dual e true x y z)⟩

theorem stable_zero (d : Frame K e f o) :
    Stable K e f o ↔ Overlap K e f o ∧ DetectsZero (Walk K e f o) e o := by
  refine ⟨fun h => ⟨((retained_iff d).mp h).1,detected (fixed_datum.mp h.fixed)⟩,?_⟩
  rintro ⟨v,s⟩
  obtain ⟨p,g⟩ := calibrated d v
  exact ⟨d,(overlap_reflects d).mp v,(silence_iff p g).mp s⟩

theorem detects_all (d : Frame K e f o) (v : Overlap K e f o) :
    DetectsZero (Walk K e f o) e o ↔ Survives K (Walk K e f o) o :=
  ⟨fun s => ((stable_actions d).mp ((stable_zero d).mpr ⟨v,s⟩)).2,
    fun s => ((stable_zero d).mp ((stable_actions d).mpr
      ⟨(overlap_reflects d).mp v,s⟩)).2⟩

#print axioms detects_dense
#print axioms detects_datum
#print axioms detected
#print axioms silence_iff
#print axioms calibrated
#print axioms stable_zero
#print axioms detects_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
