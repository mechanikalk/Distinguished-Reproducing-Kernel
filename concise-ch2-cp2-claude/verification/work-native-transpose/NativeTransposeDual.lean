import NativeTransposeSolution

/-! Recover the measurement decoder and exact table tests with the existing closure hypotheses. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem transpose_table : ClosedDrawing K ↔
    ∃ e f i b, let Q := TableEdges K
      SupportedTranspose Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  apply translation_table.trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (supported_translation.symm.trans supported_transpose) Iff.rfl

theorem MotionTest.transpose_solution (m : MotionTest Q e f o) (v : MotionGraph Q e f o A) :
    let h := motion_test.mp m
    let J := Build Q e f o
    let F := FlagPlane (KernelEdges J) e f
    let p := (start_iff.mp h).realizes.1.spine
    Cover F (east p) → Settled F (east p) →
    TransposeState J e f o ∧ Decoded Q e f o J A ∧
    ClosedDrawing (Table J (Flag.point (Q:=KernelEdges J) (e:=e) (f:=f))) ∧
    (∃ L, Polar.Closure J L e f o ∧
      ClosedDrawing (Table L (Flag.point (Q:=KernelEdges J) (e:=e) (f:=f)))) ∧
    (∀ j, Generator F (east p) j ↔ SupportedTranspose F (east p) (north p) j) ∧
    (∀ j, Generator F (east p) j → TransposeReport F (east p) (north p) j) := by
  intro h J F p cov s
  have k := (shear_build h).1
  obtain ⟨L,c,_⟩ := (rebuild h).2.2.2.1
  obtain ⟨j,l,g,_⟩ := (closure_iff.mp c).solution cov s
  exact ⟨transpose_full.mpr (k.under k.both.1).motions,k.decode v,j,⟨_,c,l⟩,
    fun i => (g i).trans (supported_polarTransport.symm.trans supported_transpose),
    fun i t => transpose_report (supported_polarTransport.mpr ((g i).mp t))⟩

theorem transpose_closed (h : ClosedDrawing K) :
    ∃ e f o b, let Q := TableEdges K
      Normalized Q e f o ∧ AreaReplay Q e b K ∧
      (∃ J L, (Agree J K ∨ Agree L K) ∧ Polar.Closure J L e f o ∧
        TransposeState J e f o ∧ SymmetryTest J e f o) ∧
      (∃ j l, Opposite Q e f j l ∧ j≠l ∧ ∀ x, SupportedTranspose Q e f x ↔ x=j ∨ x=l) ∧
      (∀ j, Generator Q e j ↔ SupportedTranspose Q e f j) ∧
      (∀ j, Generator Q e j → TransposeReport Q e f j) := by
  obtain ⟨e,f,o,b,n,a,⟨J,L,r,c,_⟩,⟨j,l,v,d,t⟩,g,_⟩ := Reproduction.closed_solution h
  have m := fixed_datum.mpr (closure_iff.mp c).1
  have u := fixed_datum.mp m
  refine ⟨e,f,o,b,n,a,⟨J,L,r,c,transpose_bootstrap.mp (symmetry_datum.mpr u),
      symmetry_datum.mpr u⟩,
    ⟨j,l,v,d,fun x => supported_transpose.symm.trans (supported_tableResponse.trans (t x))⟩,
    fun x => (g x).trans (supported_tableResponse.symm.trans supported_transpose),
    fun i h => transpose_report (supported_tableResponse.mpr ((g i).mp h))⟩

#print axioms transpose_table
#print axioms MotionTest.transpose_solution
#print axioms transpose_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
