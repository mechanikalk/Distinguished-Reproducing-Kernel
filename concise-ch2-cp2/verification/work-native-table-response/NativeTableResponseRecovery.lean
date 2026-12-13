import NativeTableResponseRigidity
import NativeTableResponseCenter
import NativeTableResponseMixed

/-! Neither the arithmetic nor the common reconstruction requires a functional table. The new proof passes through the commuting products xy and yx. -/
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

theorem MotionData.anchor (d : MotionData K e f o) : Anchor (KernelEdges K) e :=
  (motion_iff.mp d).anchor

theorem MotionData.comm (d : MotionData K e f o) : Abelian (KernelEdges K) e f :=
  mixed_comm d.spine (motion_iff.mp d).mixed

theorem MotionData.readings (d : MotionData K e f o) :
    Agree (ReadQ K) (Projective.quadrance (KernelEdges K) e true) ∧
    Agree (ReadS K) (Projective.spread (KernelEdges K) e true) :=
  extract_readings d.spine d.anchor (motion_iff.mp d).row (motion_iff.mp d).unit

theorem MotionData.normalized (d : MotionData K e f o) : Normalized (KernelEdges K) e f o :=
  Polar.normalized d.spine d.anchor

theorem MotionData.decode (d : MotionData K e f o)
    (v : Agree A (ReadQ K) ∨ Agree A (ReadS K)) :
    let Q := KernelEdges K
    Flow.Arithmetic Q e A ∧ AreaArithmetic Q e f A ∧
    (∀ x y q t, Flow.Rebuild A x y q t ↔ GramAreas Q e f true x y q t) ∧
    Agree (Remeasure A) (Dual Q e true) := by
  have ch : Flow.Channel (KernelEdges K) e A :=
    v.imp (fun h x y z => (h x y z).trans (d.readings.1 x y z))
      (fun h x y z => (h x y z).trans (d.readings.2 x y z))
  obtain ⟨r,s⟩ := Polar.decode d.spine d.anchor d.comm ch
  exact ⟨r,direct_area_arithmetic d.spine d.anchor r,s,remeasure d.spine d.anchor d.comm ch⟩

theorem MotionData.quadrance (d : MotionData K e f o) :
    Agree (FromQuadrance K) (Dual (KernelEdges K) e true) :=
  (d.decode (A:=ReadQ K) (.inl fun _ _ _ => Iff.rfl)).2.2.2

theorem MotionData.spread (d : MotionData K e f o) :
    Agree (FromSpread K) (Dual (KernelEdges K) e true) :=
  (d.decode (A:=ReadS K) (.inr fun _ _ _ => Iff.rfl)).2.2.2

theorem MotionData.common (d : MotionData K e f o) :
    Agree (FromQuadrance K) (FromSpread K) :=
  fun x y z => (d.quadrance x y z).trans (d.spread x y z).symm

theorem PencilData.motion (d : PencilData K e f o) : MotionData K e f o :=
  motion_iff.mpr d.candidate.1

#print axioms MotionData.anchor
#print axioms MotionData.comm
#print axioms MotionData.readings
#print axioms MotionData.normalized
#print axioms MotionData.decode
#print axioms MotionData.quadrance
#print axioms MotionData.spread
#print axioms MotionData.common
#print axioms PencilData.motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
