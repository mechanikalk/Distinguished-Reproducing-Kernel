import NativeTriangleLevels

/-! Identify the two supported generators with the two coordinate frames. The converse retains contact, coverage and settling on the recovered geometry. -/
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


theorem triangle_table : ClosedDrawing K ↔
    ∃ e f i b, let Q := TableEdges K
      SupportedTriangle Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  apply axial_table.trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (supported_axial.symm.trans supported_triangle) Iff.rfl

theorem triangle_closed : ClosedDrawing K ↔
    ∃ e f i b, let Q := TableEdges K
      ((∃ o, CoordinateRecovery Q e f o i) ∧ OrbitPlane.Contact Q e f ∧
        Continuity.Cover Q e ∧ Settled Q e) ∧ Agree K (Dual Q e b) := by
  apply triangle_table.trans
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  exact ⟨fun ⟨s,u,g⟩ => ⟨triangle_support.mp ⟨s,u⟩,g⟩,
    fun ⟨t,g⟩ => ⟨(triangle_support.mpr t).1,(triangle_support.mpr t).2,g⟩⟩

theorem triangle_recovery (d : ClosedDrawing K) :
    ∃ e f o b, let Q := TableEdges K
      Agree K (Dual Q e b) ∧ PreservesKernel Q K ∧
      (∃ i j, i≠j ∧ Opposite Q e f i j ∧ ∀ x, SupportedTriangle Q e f x ↔ x=i ∨ x=j) ∧
      (∀ x, SupportedTriangle Q e f x ↔ CoordinateRecovery Q e f o x) ∧
      (∀ A, RowGraph Q e f o A → ∀ x, TablePhase A x ↔ SupportedTriangle Q e f x) ∧
      (∀ i, SupportedTriangle Q e f i → TriangleReport Q e f i) := by
  obtain ⟨e,f,o,b,g,k,_,_,_,_,obs,⟨i,j,opp,ne,pair⟩,test,_⟩ := axial_closed d
  have eq (x : X) := (supported_triangle (Q:=TableEdges K) (e:=e) (f:=f) (i:=x)).symm.trans supported_axial
  have h := g.1.geometry
  have inv := (invariant_datum.mpr (phase_tests_iff.mp g).1).2
  have keeps : PreservesKernel (TableEdges K) K := by
    intro D m r
    have t := invariant_kernel h inv b D m r
    exact ⟨t.1,t.2.1,fun a l z => (k _ _ z).trans ((t.2.2 a l z).trans (k _ _ z).symm)⟩
  refine ⟨e,f,o,b,k,keeps,⟨i,j,ne,opp,fun x => (eq x).trans (pair x)⟩,?_,
    fun A v x => (obs A v x).trans (eq x).symm,fun _ s => triangle_report (supported_triangle.mpr s)⟩
  intro x
  exact ((eq x).trans (test x)).trans (Iff.trans
    ⟨fun a => ⟨g.1,(rigid_frame_iff h).mpr ⟨inv,a⟩⟩,fun t => t.2.1⟩ coordinate_iff)

#print axioms triangle_table
#print axioms triangle_closed
#print axioms triangle_recovery
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
