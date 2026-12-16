import NativePairedActionsReply
import NativePairedActionsFixed

/-! Recover the same chord graph and all probe classes from just the transformations of the table. A single coherent occupied cell per class will suffice. -/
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

variable (d : Frame K e f o)
include d


theorem Frame.step : ShiftBy (KernelEdges K) e f o x y z ↔ Join (KernelEdges K) e x y z :=
  (shift_iff d.spine).trans (join_iff d.spine).symm

theorem Frame.send : Apply K e o x y z ↔ Send (KernelEdges K) e x y z :=
  d.apply_iff.trans (send_iff d.spine).symm

theorem Frame.width : Aperture K e f o x w ↔ Width (KernelEdges K) e x w :=
  exists_congr fun _ => and_congr d.send d.step

theorem Frame.measure : MeasureAt K e f o x z ↔ Density (KernelEdges K) e x z := by
  refine or_congr ?_ (and_congr (not_congr (exists_congr fun _ => d.width)) Iff.rfl)
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr ?_ ?_
  · exact and_congr d.width (and_congr d.width (and_congr d.step (and_congr Iff.rfl d.step)))
  · exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr d.send (and_congr d.send (and_congr d.send d.send))

theorem Frame.reply : Agree (Reply K e f o) (Scan (KernelEdges K) e) := by
  intro x y z
  obtain ⟨a,_,g,_⟩ := pair_value d.spine x y
  apply Iff.trans _ (scan_iff d.spine g).symm
  constructor
  · rintro ⟨_,t,h⟩
    obtain rfl := pair_unique d.spine (d.test_iff.mp t) g
    exact d.measure.mp h
  · exact fun h => ⟨_,d.test g,d.measure.mpr h⟩

theorem Frame.occupied : Occupied K e o ↔ Visible K e := by
  constructor
  · intro h a r
    obtain ⟨_,_,_,g,k⟩ := h a r
    exact ⟨_,_,_,(probe_equal d.spine (d.test_iff.mp g) (d.spine.unit_pair r)).mpr rfl,k⟩
  · intro h a r
    obtain ⟨_,_,_,g,k⟩ := h a r
    exact ⟨_,_,_,d.test ((probe_pair d.spine g _).mpr (d.spine.unit_pair r)),k⟩

#print axioms Frame.step
#print axioms Frame.send
#print axioms Frame.width
#print axioms Frame.measure
#print axioms Frame.reply
#print axioms Frame.occupied
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
