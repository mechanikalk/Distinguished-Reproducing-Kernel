import NativeTableResponseUnique
import NativeTableResponseChoice
import NativeTableResponseChoicesDepth

/-! The single reference measurement forces the stopping depth. The operators commute as a consequence, so all order choices agree. -/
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

theorem FreeData.pencil (h : FreeData K e f o) : PencilData K e f o :=
  ⟨h.1,h.2.1,path_return h.1.spine (free_anchor h) h.2.1 h.2.2.1 h.2.2.2⟩

theorem free_iff : FreeData K e f o ↔ PencilData K e f o := by
  refine ⟨FreeData.pencil,fun d => ?_⟩
  obtain ⟨l,probes,sync,s⟩ := timed_iff.mpr d
  exact ⟨l,probes,(choice_sync d.spine d.comm).mpr sync,s⟩

theorem free_response : FreeData K e f o ↔ Reproduces K e f o :=
  free_iff.trans pencil_response

theorem free_pair : FreeData K e f o ↔
    ∃ L, Polar.Closure K L e f o ∧ ∀ B, Polar.Closure K B e f o → Agree B L :=
  free_response.trans reproduce_pair

theorem FreeData.depth (h : FreeData K e f o) (k : K e e t) :
    let Q := KernelEdges K
    Path Q e U V z t ↔ ∃ i j,
      (Advance Q e U V e i ∨ Advance Q e V U e i) ∧
      (Advance Q e U V i j ∨ Advance Q e V U i j) ∧
      (Advance Q e U V j z ∨ Advance Q e V U j z) := by
  have p := h.1.spine
  obtain ⟨_,_,_,two,sq,cu⟩ := diagonal_exists p
  obtain rfl := ((sample_iff p two sq cu).mp h.2.2.2 t).mp k
  exact path_three p (free_anchor h) two sq cu

#print axioms FreeData.pencil
#print axioms free_iff
#print axioms free_response
#print axioms free_pair
#print axioms FreeData.depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
