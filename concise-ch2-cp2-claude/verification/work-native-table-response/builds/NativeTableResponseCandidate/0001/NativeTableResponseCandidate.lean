import NativeTableResponseOrder
import NativeTableResponseUnpinned
import NativeTableResponseExtract
import NativeTableResponseRemeasure

/-! The diagonal may stop at any allowed label. Functionality and the two motion orders suffice for arithmetic before exact reproduction. -/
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

theorem Candidate.spine (d : Candidate K e f o) : Spine (KernelEdges K) e f o := d.1.1.spine

theorem Candidate.anchor (d : Candidate K e f o) : Anchor (KernelEdges K) e := d.1.anchor

theorem Candidate.comm (d : Candidate K e f o) : Abelian (KernelEdges K) e f := by
  obtain ⟨_,k⟩ := d.1.2.2.2
  exact arbitrary_comm d.spine d.1.2.2.1 k (d.1.nonempty k) d.2

theorem Candidate.readings (d : Candidate K e f o) :
    Agree (ReadQ K) (Projective.quadrance (KernelEdges K) e true) ∧
    Agree (ReadS K) (Projective.spread (KernelEdges K) e true) :=
  extract_readings d.spine d.anchor d.1.row (extract_label d.spine d.1.2.1 d.2 d.1.row)

theorem Candidate.normalized (d : Candidate K e f o) : Normalized (KernelEdges K) e f o :=
  Polar.normalized d.spine d.anchor

theorem Candidate.arithmetic (d : Candidate K e f o) :
    let Q := KernelEdges K
    (Flow.Arithmetic Q e (ReadQ K) ∧ AreaArithmetic Q e f (ReadQ K)) ∧
    (Flow.Arithmetic Q e (ReadS K) ∧ AreaArithmetic Q e f (ReadS K)) := by
  have r := (decode d.spine d.anchor d.comm (.inl d.readings.1)).1
  have s := (decode d.spine d.anchor d.comm (.inr d.readings.2)).1
  exact ⟨⟨r,direct_area_arithmetic d.spine d.anchor r⟩,
    ⟨s,direct_area_arithmetic d.spine d.anchor s⟩⟩

theorem Candidate.quadrance (d : Candidate K e f o) :
    Agree (FromQuadrance K) (Dual (KernelEdges K) e true) :=
  remeasure d.spine d.anchor d.comm (.inl d.readings.1)

theorem Candidate.spread (d : Candidate K e f o) :
    Agree (FromSpread K) (Dual (KernelEdges K) e true) :=
  remeasure d.spine d.anchor d.comm (.inr d.readings.2)

theorem PencilData.candidate (d : PencilData K e f o) : Candidate K e f o := by
  refine ⟨(free_iff.mpr d).uncalibrated,?_⟩
  intro x y z w k l
  obtain ⟨_,_,_,one⟩ := dual_value d.spine d.anchor d.comm true x y
  exact (one z ((d.agree _ _ _).mp k)).trans (one w ((d.agree _ _ _).mp l)).symm

#print axioms Candidate.spine
#print axioms Candidate.anchor
#print axioms Candidate.comm
#print axioms Candidate.readings
#print axioms Candidate.normalized
#print axioms Candidate.arithmetic
#print axioms Candidate.quadrance
#print axioms Candidate.spread
#print axioms PencilData.candidate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
