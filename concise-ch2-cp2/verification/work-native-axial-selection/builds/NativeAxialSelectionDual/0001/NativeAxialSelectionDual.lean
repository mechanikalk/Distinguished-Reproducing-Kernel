import NativeAxialSelectionLevels

/-! Both projective graphs on the compact member of a closed drawing give back that same member. -/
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

theorem axial_table : ClosedDrawing K ↔
    ∃ e f i b, let Q := TableEdges K
      SupportedAxial Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  apply intrinsicTest_table.trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (supported_intrinsicTest.symm.trans supported_axial) Iff.rfl

theorem axial_closed (h : ClosedDrawing K) :
    ∃ e f o b, let Q := TableEdges K
      PhaseTests Q e f o ∧ Agree K (Dual Q e b) ∧ AreaReplay Q e b K ∧
      Partners (Dual Q e true) (Dual Q e false) e f o ∧
      PhaseSolution (RowQuadrance Q e f o) (Dual Q e true) e f o ∧
      PhaseSolution (RowSpread Q e f o) (Dual Q e true) e f o ∧
      (∀ A, RowGraph Q e f o A → ∀ x, TablePhase A x ↔ SupportedAxial Q e f x) ∧
      (∃ j l, Opposite Q e f j l ∧ j≠l ∧ ∀ x, SupportedAxial Q e f x ↔ x=j ∨ x=l) ∧
      (∀ x, SupportedAxial Q e f x ↔ PhaseImage Q e x) ∧
      (∀ i, Generator Q e i → AxialReport Q e f i) := by
  obtain ⟨e,f,o,b,d,_,_,r,_,_,cov,s⟩ := h.read
  have p := d.spine
  have a := d.plane.anchor
  have c : Abelian (TableEdges K) e f := fun t => abelian_of_planar d.plane t
  have m := (planar_iff.mp d.plane).mobile p.origin
  have gen (j) : Generator (TableEdges K) e j ↔ SupportedAxial (TableEdges K) e f j :=
    (Continuity.supported_iff m cov s).trans (supported_continuity.symm.trans supported_axial)
  obtain ⟨j,l,opp,ne,all⟩ := generator_pair m cov
  have t : PhaseTests (TableEdges K) e f o := phase_tests_iff.mpr
    ⟨⟨plane_tests (spine_geometry p a),(dilation_abelian p a).mpr c⟩,j,(all j).mpr (.inl rfl)⟩
  obtain ⟨_,pair,q,v,test,_⟩ := phase_bootstrap t
  have val : Agree K (Dual (TableEdges K) e b) := fun x y z =>
    (r.replayQ x y z).trans (from_metric m (.inl r.quadrance) b x y z)
  exact ⟨e,f,o,b,t,val,r,pair,q,v,fun A w x => ((test A w).1.generator x).trans (gen x),
    ⟨j,l,opp,ne,fun x => (gen x).symm.trans (all x)⟩,
    fun x => (gen x).symm.trans (phase_tests_generator t),
    fun _ g => axial_report (generator_basis m cov s g).inputs⟩

#print axioms axial_table
#print axioms axial_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
