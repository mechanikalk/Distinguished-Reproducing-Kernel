import FrameMarks
import FrameBridgeMetrics
import FrameGraphs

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

/-- No pair motion is needed when the original return is available.
    The two columns of the old marks are already complete. -/
theorem marked_chart (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) :
    let B := fun x => (G x e,G x f)
    B e=pe ∧ B f=pf ∧ B o=po ∧
    (∀ p : Pt F, ∃ x : X, B x=p) ∧ (∀ x y, h (B x) (B y)=G x y) ∧
    (∀ x y, B x=B y ↔ SameRow (Links K) x y) ∧
    Bridge (Links K) (Links (Entries (compactPoint (F:=F)))) (fun x p => B x=p) := by
  intro B
  obtain ⟨ee,ff,ef,fe,zero⟩ := marked_gram r link her span
  have gram (x y) : h (B x) (B y)=G x y := by
    dsimp only [B,h]
    rw [her,her]
    exact (mark_expansion r link her span _ _).symm
  have onto (p : Pt F) : ∃ x, B x=p := by
    obtain ⟨x,vals⟩ := span e f p.1 p.2
    exact ⟨x,pair_eq (by rw [vals,ee,fe,mul_zero,add0,mul1])
      (by rw [vals,ef,ff,mul_zero,zero_add,mul1])⟩
  refine ⟨pair_eq ee ef,pair_eq fe ff,pair_eq (by rw [←her e o,zero,cj0])
    (by rw [←her f o,zero,cj0]),onto,gram,coordinate_rows r link gram,fun x => ⟨_,rfl⟩,onto,?_⟩
  rintro x y _ _ rfl rfl
  have read : G x y= -𝟙 ↔ Q (B x) (B y) := by unfold Q; rw [gram]
  exact (RayCycle.compact_link r).symm.trans
    ((link _ _).trans (read.trans ((ReflectionExamples.model_frame F).2 _ _)))

/-- The zero comparisons suffice to identify all the positive and
    reciprocal cubic outputs, and the original metric domain. -/
theorem chart_labels (r : ReturnsAt K e f o)
    (bridge : Bridge (Links K) (Links (Entries (compactPoint (F:=F)))) (fun x p => B x=p))
    (mark : B e=pe) :
    (∀ x y z, K x y z ↔ compactPoint (B x) (B y)=B z) ∧
    (∀ x y z, Dual (Links K) e false x y z ↔ negPoint (B x) (B y)=B z) ∧
    (∀ sign x y, Projective.domain (Links K) e sign x y ↔
      Projective.domain (Links (Entries compactPoint)) pe sign (B x) (B y)) ∧
    (∀ sign x y z w, Projective.metric (Links K) e sign x y z w ↔
      Projective.metric (Links (Entries compactPoint)) pe sign (B x) (B y) (B z) (B w)) := by
  have s := (ReflectionExamples.model_frame F).1.spine
  have tr := xfer_dual r.spine s bridge mark
  have ag := (Release.geometry r).2.2.2
  exact ⟨fun x y z => (ag x y z).trans ((tr true rfl rfl rfl).trans
      (event_compact_graph F _ _ _)),
    fun x y z => (tr false rfl rfl rfl).trans (event_signed_graph F _ _ _),
    fun sign x y => xfer_domain r.spine s bridge mark sign rfl rfl,
    fun sign x y z w => xfer_metric r.spine s bridge mark sign rfl rfl rfl rfl⟩

#print axioms marked_chart
#print axioms chart_labels
end Concise.FieldModel.EventFrame
