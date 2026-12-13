import NativeTranslationSolution

/-! The supported report and its link to both signed tables. The lifted solution retains the cover and settling premises. -/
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

theorem translation_table : ClosedDrawing K ↔
    ∃ e f i b, let Q := TableEdges K
      SupportedTranslation Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  apply cell_table.trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (supported_cell.symm.trans supported_translation) Iff.rfl

theorem MotionTest.translation_solution (m : MotionTest Q e f o) (v : MotionGraph Q e f o A) :
    let h := motion_test.mp m
    let J := Build Q e f o
    let F := FlagPlane (KernelEdges J) e f
    let p := (start_iff.mp h).realizes.1.spine
    Cover F (east p) → Settled F (east p) →
    MotionState Q e f o J ∧ MotionRecovery Q e f o J A ∧
    ClosedDrawing (Table J (Flag.point (Q:=KernelEdges J) (e:=e) (f:=f))) ∧
    (∃ L, Polar.Closure J L e f o ∧
      ClosedDrawing (Table L (Flag.point (Q:=KernelEdges J) (e:=e) (f:=f)))) ∧
    (∀ j, Generator F (east p) j ↔ SupportedTranslation F (east p) (north p) j) ∧
    (∀ j, Generator F (east p) j → TranslationReport F (east p) (north p) j) := by
  intro h J F p cov s
  have k := translation_state.mpr (cell_state.mpr (extends_iff.mpr (shear_build h).1))
  obtain ⟨L,c,_⟩ := (rebuild h).2.2.2.1
  obtain ⟨j,l,g,_⟩ := (closure_iff.mp c).solution cov s
  exact ⟨motion_state.mpr k,motion_recovery k v,j,⟨_,c,l⟩,
    fun i => (g i).trans (supported_polarTransport.symm.trans supported_translation),
    fun i t => translation_report (supported_polarTransport.mpr ((g i).mp t))⟩

theorem translation_closed (h : ClosedDrawing K) :
    ∃ e f o b, let Q := TableEdges K
      Normalized Q e f o ∧ AreaReplay Q e b K ∧
      (∃ J L, (Agree J K ∨ Agree L K) ∧ Polar.Closure J L e f o ∧
        MotionState (KernelEdges J) e f o J ∧ TableTest J e f o) ∧
      (∃ j l, Opposite Q e f j l ∧ j≠l ∧ ∀ x, SupportedTranslation Q e f x ↔ x=j ∨ x=l) ∧
      (∀ j, Generator Q e j ↔ SupportedTranslation Q e f j) ∧
      (∀ j, Generator Q e j → TranslationReport Q e f j) := by
  obtain ⟨e,f,o,b,n,a,⟨J,L,r,c,_⟩,⟨j,l,v,d,t⟩,g,_⟩ := Reproduction.closed_solution h
  have m := fixed_datum.mpr (closure_iff.mp c).1
  have u := fixed_datum.mp m
  refine ⟨e,f,o,b,n,a,⟨J,L,r,c,motion_table.mp (table_datum.mpr u),
      table_datum.mpr u⟩,
    ⟨j,l,v,d,fun x => supported_translation.symm.trans (supported_tableResponse.trans (t x))⟩,
    fun x => (g x).trans (supported_tableResponse.symm.trans supported_translation),
    fun i h => translation_report (supported_tableResponse.mpr ((g i).mp h))⟩

#print axioms translation_table
#print axioms MotionTest.translation_solution
#print axioms translation_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
