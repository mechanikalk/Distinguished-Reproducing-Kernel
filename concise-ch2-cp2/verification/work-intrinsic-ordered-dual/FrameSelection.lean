import FrameUnique
import FrameSquare
import FrameDiagonal

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
variable {F X : Type} [Fld F] {G : X → X → F} {q : X → X} {u v x y : X} {a b c t : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {K : X → X → X → Prop} {e f o : X}

open NativeIncidencePlane (Origin Radial Same)
variable {P : X → X → Prop} {k w z : X}

open PhaseGrowth FrameBridge
open Probes (Entries)
variable {B : X → Pt F}

open NativeIncidencePlane (Plus Times)

open CycleForms SectionGlue Release
open ClaudeModel.SixPhase

/-- Phase existence is invariant under passage to the recovered
    coordinates. The scalar type need not be the point type. -/
theorem frame_centre (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) :
    CentreRoots K ↔ ∃ i : F, i*i= -𝟙 ∧ i†= -i := by
  let M := Entries (compactPoint (F:=F))
  let B := fun x => (G x e,G x f)
  obtain ⟨be,_,_,onto,_,_,bridge⟩ := marked_chart r link her span
  have pos := (chart_labels r bridge be).1
  have eq (x y z : X) : K x y z ↔ M (B x) (B y) (B z) := pos x y z
  have other := (ReflectionExamples.model_frame F).1
  refine (Cycle.roots r).symm.trans (Iff.trans ?_
    ((Cycle.roots other).trans (RankTest.model_centre F)))
  constructor
  · rintro ⟨u,v,⟨x,y,xy,yx⟩,uv⟩
    exact ⟨B u,B v,⟨B x,B y,(eq _ _ _).mp xy,(eq _ _ _).mp yx⟩,
      (bridge.edge rfl rfl).mp uv⟩
  rintro ⟨u,v,⟨x,y,xy,yx⟩,uv⟩
  obtain ⟨i,rfl⟩ := onto u
  obtain ⟨j,rfl⟩ := onto v
  obtain ⟨k,rfl⟩ := onto x
  obtain ⟨l,rfl⟩ := onto y
  exact ⟨i,j,⟨k,l,(eq _ _ _).mpr xy,(eq _ _ _).mpr yx⟩,(bridge.edge rfl rfl).mpr uv⟩

theorem frame_recurrence (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) :
    CentreRoots K ↔ ∃ x y : Pt F, Recurrent compactPoint negPoint po x y := by
  refine (frame_centre r link her span).trans ?_
  constructor
  · rintro ⟨a,sq,sk⟩
    exact ⟨pe,_,recurrent_read.mpr ⟨pe_ne,a,sq,sk,rfl⟩⟩
  rintro ⟨_,_,m⟩
  obtain ⟨_,a,sq,sk,_⟩ := recurrent_read.mp m
  exact ⟨a,sq,sk⟩

/-- A re-run on the original carrier and a finite experiment in the
    recovered plane give equivalent tests. -/
theorem rerun_finite (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) :
    let L := Dual (Links K) e false
    let E : P3 F := (𝟙,po)
    let J := H ((four + 𝟙) * Fld.inv (three : F)) (four * Fld.inv three)
    (∃ u, ∃ D : X → X → Prop, D o o ∧ D e u ∧ (∀ y, ∃ x, D x y) ∧
      WholeComparison (fun x y z => ∃ a b, D x a ∧ D y b ∧ K a b z) ∧
      Radial (fun x y => K x y o) e u ∧ ∃ a b, K u e a ∧ L u e b ∧ L a b o) ↔
    (∀ Z W, hh (J Z) W = hh Z (J W)) ∧
    (∀ Z W, hhMinus (J Z) (J W) = hhMinus Z W) ∧
    (∀ Z W, kkMinus (J Z) (J W) = kkMinus Z W) ∧
    ∃ U : P3 F → P3 F, kk (U E) E=𝟘 ∧ U (U E)=(-𝟙,po) ∧
      J (U E) = U (J E) ∧ ∀ Z W, kk (U Z) (U W)=kk Z W :=
  (FrameJoint.rerun_roots r).trans
    ((frame_recurrence r link her span).trans (frame_example_iff F))

theorem frame_real_excluded (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) (real : ∀ a : F, a†=a) :
    ¬ CentreRoots K := by
  intro c
  obtain ⟨a,sq,sk⟩ := (frame_centre r link her span).mp c
  exact (opposite_branch sk sq).2.2 ((real a).symm.trans sk)

#print axioms frame_centre
#print axioms frame_recurrence
#print axioms rerun_finite
#print axioms frame_real_excluded
end Concise.FieldModel.EventFrame
