import NativePairedActionsSolution

/-! Closing the two drawings still requires coverage and settling. Every closed drawing recovers the paired frame, the one-cell test and the operations from either projection on its compact partner. -/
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

theorem exact_table : ClosedDrawing K ↔
    ∃ e f i b, let Q := TableEdges K
      SupportedPairedActions Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  apply Reproduction.exact_table.trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (supported_tableResponse.symm.trans supported_pairedActions) Iff.rfl

theorem Input.solution (h : Input K e f o) (v : Occupied K e o) (w : Projected K e f o A) :
    let J := Reconstitute A
    let Q := FlagPlane (KernelEdges J) e f
    let p := (rebuilds_iff.mp (h.reflexive v w)).spine
    Cover Q (east p) → Settled Q (east p) →
    Calculates K e f o A ∧
    ClosedDrawing (Table J (Flag.point (Q:=KernelEdges J) (e:=e) (f:=f))) ∧
    (∃ L, Polar.Closure J L e f o ∧
      ClosedDrawing (Table L (Flag.point (Q:=KernelEdges J) (e:=e) (f:=f)))) ∧
    (∀ j, Generator Q (east p) j ↔ SupportedPairedActions Q (east p) (north p) j) ∧
    (∀ j, Generator Q (east p) j → PairedActionsReport Q (east p) (north p) j) := by
  intro J Q p cov s
  obtain ⟨L,c,_⟩ := bootstrap.mp (h.reflexive v w)
  obtain ⟨j,l,g,_⟩ := (closure_iff.mp c).solution cov s
  exact ⟨h.calculates v w,j,⟨_,c,l⟩,
    fun i => (g i).trans (supported_polarTransport.symm.trans supported_pairedActions),
    fun i t => pairedActions_report (supported_polarTransport.mpr ((g i).mp t))⟩

theorem closed_solution (h : ClosedDrawing K) :
    ∃ e f o b, let Q := TableEdges K
      Normalized Q e f o ∧ AreaReplay Q e b K ∧
      (∃ J L, (Agree J K ∨ Agree L K) ∧ Polar.Closure J L e f o ∧
        Rebuilds J e f o ∧ AtUnit J e f o ∧
        ∀ A, Projected J e f o A → Calculates J e f o A ∧ Agree J (Reconstitute A)) ∧
      (∃ j l, Opposite Q e f j l ∧ j≠l ∧ ∀ x, SupportedPairedActions Q e f x ↔ x=j ∨ x=l) ∧
      (∀ j, Generator Q e j ↔ SupportedPairedActions Q e f j) ∧
      (∀ j, Generator Q e j → PairedActionsReport Q e f j) := by
  obtain ⟨e,f,o,b,n,a,⟨J,L,r,c,_⟩,⟨j,l,v,d,t⟩,g,_⟩ := Reproduction.closed_solution h
  have m := rebuilds_iff.mpr (closure_iff.mp c).1
  refine ⟨e,f,o,b,n,a,⟨J,L,r,c,m,(unit_iff.mp m).2,?_⟩,
    ⟨j,l,v,d,fun x => supported_pairedActions.symm.trans (supported_tableResponse.trans (t x))⟩,
    fun x => (g x).trans (supported_tableResponse.symm.trans supported_pairedActions),
    fun i h => pairedActions_report (supported_tableResponse.mpr ((g i).mp h))⟩
  intro A w
  exact ⟨m.input.calculates m.occupied w,
    fun x y z => (m.2 x y z).trans (m.input.reconstitute m.occupied w x y z).symm⟩

#print axioms exact_table
#print axioms Input.solution
#print axioms closed_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
