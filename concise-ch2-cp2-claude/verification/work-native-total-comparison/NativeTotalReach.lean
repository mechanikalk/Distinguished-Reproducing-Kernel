import NativeSightBook

/-! Transport a pair of label-preserving pencil motions back from the unit axis. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem total_conjugate_action (t : Transport K D) (fix : D o o) (a : Action K o M N) :
    Action K o (Transported (Reverse D) M) (Transported (Reverse D) N) := by
  refine ⟨transport_parallel t.bridge.flip a.rows,transport_parallel t.bridge.flip a.cols,
    ⟨o,o,fix,a.left,fix⟩,⟨o,o,fix,a.right,fix⟩,?_⟩
  rintro x y u v ⟨_,_,dx,mx,du⟩ ⟨_,_,dy,ny,dv⟩ z
  exact (t.2.2 dx dy z).trans ((a.labels mx ny z).trans (t.2.2 du dv z).symm)

theorem total_action_reach (d : Datum K e f o) (nx : ¬ Origin (KernelEdges K) x)
    (a : Aligned (KernelEdges K) x y) :
    y=o ∨ ∃ M N, Action K o M N ∧ M x y := by
  have p := d.spine
  obtain ⟨D,r,t,b,xr,rr,_⟩ := datum_moves d x
  obtain ⟨s,ys⟩ := b.left y
  have nr : ¬ Origin (KernelEdges K) r := fun h => nx ((b.origin xr).mpr h)
  obtain ⟨z,rz,row⟩ := four_aligned b xr ys a
  have rs := (p.aligned_axis s).mp ⟨z,(p.pencil rr nr z).mp rz,row⟩
  rcases p.split rs with zero|ns
  · exact .inl (p.pin ((b.origin ys).mpr zero))
  obtain ⟨_,_,first,er,_⟩ := datum_reach d r rr nr
  obtain ⟨_,_,second,es,_⟩ := datum_reach d s rs ns
  exact .inr ⟨_,_,total_conjugate_action t (p.bridge_pin b) (first.reverse.compose second),
    r,s,xr,⟨e,er,es⟩,ys⟩

#print axioms total_conjugate_action
#print axioms total_action_reach
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
