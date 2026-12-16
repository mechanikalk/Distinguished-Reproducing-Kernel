import CycleRoot
import CycleEmit


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

/-- Inspect just one reversed pair of entries and the incidence of their labels. -/
def OrthogonalOutputs (K : X → X → X → Prop) (u v : X) : Prop :=
  (∃ x y, K x y u ∧ K y x v) ∧ Links K u v

theorem output_iff (law : ReturnsAt K e f o) :
    OrthogonalOutputs K u v ↔ Adjoint (Links K) e f u v ∧
      Times (Links K) e f u v e ∧ Plus (Links K) e f u v o := by
  constructor
  · rintro ⟨⟨_,_,xy,yx⟩,edge⟩
    exact ⟨flip law xy yx,root law (flip law xy yx) edge⟩
  rintro ⟨adj,mul,zero⟩
  obtain ⟨z,zu,zv⟩ := emitted law adj mul zero
  exact ⟨⟨z,e,zu,zv⟩,orthogonal law adj mul zero⟩

theorem phase_iff (law : ReturnsAt K e f o) :
    (∃ v, OrthogonalOutputs K u v) ↔ PhaseImage (Links K) e u := by
  obtain ⟨p,anc,_⟩ := Release.geometry law
  exact Iff.trans ⟨fun ⟨v,h⟩ => ⟨v,(output_iff law).mp h⟩,
    fun ⟨v,h⟩ => ⟨v,(output_iff law).mpr h⟩⟩ (phase_image_iff p anc).symm

theorem orientations (law : ReturnsAt K e f o) (test : OrthogonalOutputs K u v) :
    u ≠ v ∧ ∀ x, (∃ y, OrthogonalOutputs K x y) ↔ x = u ∨ x = v := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  have pair := (output_iff law).mp test
  obtain ⟨j,d,z,all⟩ := phase_pair p anc ab (i:=u) ⟨v,pair⟩
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin z pair.2.2
  exact ⟨d,fun x => (phase_iff law).trans (all x)⟩

theorem central (law : ReturnsAt K e f o) :
    (∃ v, OrthogonalOutputs K u v) ↔
      ∃ D, CentralMotion K D ∧ SquaresTo K D (HalfTurn (Links K)) ∧ D e u :=
  (phase_iff law).trans (central_image law.source u)

theorem roots (law : ReturnsAt K e f o) :
    (∃ u v, OrthogonalOutputs K u v) ↔ CentreRoots K := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  refine Iff.trans ?_ ((centre_roots_iff law.source).trans phase_tests_iff).symm
  constructor
  · rintro ⟨u,v,t⟩
    exact ⟨law.source.diagonal.tests,u,phase_generator p anc ⟨v,(output_iff law).mp t⟩⟩
  rintro ⟨_,u,g⟩
  obtain ⟨v,pair⟩ := generator_phase p anc ab g
  exact ⟨u,v,(output_iff law).mpr pair⟩

theorem joint : WholeComparison K ∧ (∃ u v, OrthogonalOutputs K u v) ↔
    ∃ e f o, PhaseDatum K e f o := by
  refine Iff.trans ?_ whole_phase_iff
  constructor
  · rintro ⟨w,pair⟩
    obtain ⟨_,_,_,law⟩ := comparison_one.mp w
    exact ⟨w,(roots law).mp pair⟩
  rintro ⟨w,h⟩
  obtain ⟨_,_,_,law⟩ := comparison_one.mp w
  exact ⟨w,(roots law).mpr h⟩

#print axioms OrthogonalOutputs
#print axioms output_iff
#print axioms phase_iff
#print axioms orientations
#print axioms central
#print axioms roots
#print axioms joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle
