import NativePairedActionsInvariant
import NativePairedActionsAlong
import NativePairedActionsMotions

/-! The earlier synchronized motion condition forces the paired frame before any value has been calibrated. It also gives the same ratios as the compact projection. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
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

theorem motion_frame (h : MotionData K e f o) : Frame K e f o := by
  obtain ⟨m,t,_⟩ := h.projection h.quadrance
  have a := datum_frame (pencil_data_iff.mp m)
  have g := t.reverse
  have site := motion_site h
  have acts (M N) := (motion_projection_actions h h.quadrance M N).symm
  obtain ⟨u,ru,hit⟩ := a.meeting
  refine ⟨h.spine.origin,⟨u,(g.radial _ _).mp ru,(g _ _).mp hit⟩,
    fun _ => ⟨h.spine.symmetric,h.spine.symmetric⟩,
    (g.same _ _ _).mp a.transverse,?_,?_,site.2.2.2,site.2.2.1,?_,?_⟩
  · intro _ _ r s b
    exact a.distinguish _ _ ((g.radial _ _).mpr r) ((g.same _ _ _).mpr s)
      ((g.same _ _ _).mpr b)
  · intro x
    exact (a.observe x).imp (g.same _ _ _).mp (fun ⟨_,r,t⟩ =>
      ⟨_,(g.radial _ _).mp r,(g _ _).mp t⟩)
  · intro x
    exact (g.radial _ _).symm.trans ((a.orbit x).trans (or_congr (g.origin _)
      (exists_congr fun M => exists_congr fun N => and_congr (acts M N) Iff.rfl)))
  · intro M N b
    exact (acts N M).mp (a.swap M N ((acts M N).mpr b))

theorem motion_ratios (h : MotionData K e f o) (x y q t : X) :
    Ratios K e f o x y q t ↔ Projective.metric (KernelEdges K) e true x y q t := by
  obtain ⟨m,g,_⟩ := h.projection h.quadrance
  have a := datum_sound (pencil_data_iff.mp m)
  exact ((motion_frame h).same_ratios a.1.1 g x y q t).trans
    ((a.ratios x y q t).trans (g.metric _ _ _ _ _ _).symm)

theorem motion_projected (h : MotionData K e f o) : Projected K e f o A ↔ Reading K A := by
  obtain ⟨m,g,q,s⟩ := h.projection h.quadrance
  have a := datum_sound (pencil_data_iff.mp m)
  apply ((motion_frame h).same_projections a.1.1 g).trans
  apply a.projected.trans
  exact ⟨fun r => r.imp (fun v x y z => (v x y z).trans (q x y z).symm)
    (fun v x y z => (v x y z).trans (s x y z).symm),
    fun r => r.imp (fun v x y z => (v x y z).trans (q x y z))
      (fun v x y z => (v x y z).trans (s x y z))⟩

#print axioms motion_frame
#print axioms motion_ratios
#print axioms motion_projected
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
