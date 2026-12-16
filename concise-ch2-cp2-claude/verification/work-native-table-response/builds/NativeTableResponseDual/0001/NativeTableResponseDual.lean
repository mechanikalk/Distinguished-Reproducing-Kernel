import NativeTableResponseSolution

/-! The supported report recovers the motion rule and both fixed-point laws for the compact partner of every closed drawing. The reverse direction retains coverage and settling on the represented plane. -/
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

theorem exact_table : ClosedDrawing K ↔
    ∃ e f i b, let Q := TableEdges K
      SupportedTableResponse Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  apply Polar.exact_table.trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (supported_polarTransport.symm.trans supported_tableResponse) Iff.rfl

theorem MotionData.solution (h : MotionData K e f o) (v : Reading K A) :
    let J := Remeasure A
    let Q := FlagPlane (KernelEdges J) e f
    let p := (h.projection (h.decode v).2.2.2).1.spine
    Cover Q (east p) → Settled Q (east p) →
    ClosedDrawing (Table J (Flag.point (Q:=KernelEdges J) (e:=e) (f:=f))) ∧
    (∃ L, Polar.Closure J L e f o ∧
      ClosedDrawing (Table L (Flag.point (Q:=KernelEdges J) (e:=e) (f:=f)))) ∧
    (∀ j, Generator Q (east p) j ↔ SupportedTableResponse Q (east p) (north p) j) ∧
    (∀ j, Generator Q (east p) j → TableResponseReport Q (east p) (north p) j) := by
  intro J Q p cov s
  obtain ⟨L,c,_⟩ := h.pair v
  obtain ⟨j,l,g,_⟩ := (closure_iff.mp c).solution cov s
  exact ⟨j,⟨_,c,l⟩,fun i => (g i).trans (supported_polarTransport.symm.trans supported_tableResponse),
    fun i t => tableResponse_report (supported_polarTransport.mpr ((g i).mp t))⟩

theorem closed_solution (h : ClosedDrawing K) :
    ∃ e f o b, let Q := TableEdges K
      Normalized Q e f o ∧ AreaReplay Q e b K ∧
      (∃ J L, (Agree J K ∨ Agree L K) ∧ Polar.Closure J L e f o ∧
        MotionData J e f o ∧ Agree J (FromQuadrance J) ∧ Agree J (FromSpread J)) ∧
      (∃ j l, Opposite Q e f j l ∧ j≠l ∧ ∀ x, SupportedTableResponse Q e f x ↔ x=j ∨ x=l) ∧
      (∀ j, Generator Q e j ↔ SupportedTableResponse Q e f j) ∧
      (∀ j, Generator Q e j → TableResponseReport Q e f j) := by
  obtain ⟨e,f,o,b,n,a,⟨L,c⟩,⟨j,l,v,d,t⟩,g,_⟩ := Polar.closed_solution h
  refine ⟨e,f,o,b,n,a,?_,⟨j,l,v,d,fun x => supported_tableResponse.symm.trans
    (supported_polarTransport.trans (t x))⟩,fun x => (g x).trans
    (supported_polarTransport.symm.trans supported_tableResponse),
    fun i h => tableResponse_report (supported_polarTransport.mpr ((g i).mp h))⟩
  rcases c with c|c
  · have r := (closure_iff.mp c).1
    exact ⟨_,_,.inl (fun _ _ _ => Iff.rfl),c,(quadrance_iff.mp r).1,
      (quadrance_iff.mp r).2,(spread_iff.mp r).2⟩
  · have r := (closure_iff.mp c).1
    exact ⟨_,_,.inr (fun _ _ _ => Iff.rfl),c,(quadrance_iff.mp r).1,
      (quadrance_iff.mp r).2,(spread_iff.mp r).2⟩

#print axioms exact_table
#print axioms MotionData.solution
#print axioms closed_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
