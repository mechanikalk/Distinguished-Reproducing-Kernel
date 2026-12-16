import NativeTableResponseClock

/-! An arbitrary stopping set is allowed. All outputs are radial. A single-valued diagonal is equivalent to single-valuedness everywhere. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem MotionData.radial (d : MotionData K e f o) (k : K x y z) :
    Radial (KernelEdges K) e z := by
  obtain ⟨_,r,g,_⟩ := pair_value d.spine x y
  obtain ⟨_,u,ua⟩ := d.spine.moves.dilations _ r
  obtain ⟨_,_,path⟩ := (d.column g u ua _).mp k
  obtain ⟨_,rz,_,one⟩ := clock_value d.spine (motion_iff.mp d).anchor u path.clock
  exact (one _ path).symm ▸ rz

theorem MotionData.functional (d : MotionData K e f o) :
    Functional K ↔ ∀ z w, K e e z → K e e w → z=w := by
  refine ⟨fun h => h e e,?_⟩
  intro one x y z w k l
  obtain ⟨_,r,g,_⟩ := pair_value d.spine x y
  obtain ⟨_,u,ua⟩ := d.spine.moves.dilations _ r
  obtain ⟨_,a,path⟩ := (d.column g u ua _).mp k
  obtain ⟨_,b,trace⟩ := (d.column g u ua _).mp l
  obtain rfl := one _ _ a b
  obtain ⟨_,_,_,val⟩ := clock_value d.spine (motion_iff.mp d).anchor u path.clock
  exact (val _ path).trans (val _ trace).symm

#print axioms MotionData.radial
#print axioms MotionData.functional
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
