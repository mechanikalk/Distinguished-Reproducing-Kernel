import ReturnPureBackTransport

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E F O : Y}
variable {C : Y → Y → Y → Prop} {A : Y → Y → Y → Y → Prop}

variable {S T : Y → Y → Prop} {B C' : Y}

theorem pure_back_frames : sgl_frame Q e o M ↔ cf_frame Q e o M :=
  sgl_exact.trans (ent_marked.trans (cpx_marked.trans oc_marked))

theorem pure_back_criterion : Concise.ContactInput.datum Q ↔ cf_datum Q :=
  sgl_literal.trans (sgl_iff.trans (ent_iff.trans
    (pmx_exact.trans (rdr_exact.trans oc_exact))))

/-- The marked chart has no loops. Its opposite keeps the simultaneous
    comparisons, with the displacement changed by intrinsic negation. -/
theorem pure_back_flip (st : Start Q e f o) (fr : sgl_frame Q e o M)
    (ok : Concise.ContactInput.datum Q) :
    sgl_frame (po_flip Q o) e o (Chain (po_neg Q o) M) ∧
    Concise.ContactInput.datum (po_flip Q o) := by
  have h := pure_back_frames.mp fr
  have seed := (cf_unmarked h).2.2.2
  have opp := cf_opposite seed
  have base := (cf_cases h).resolve_right (fun k => clean st.1.spine st.from_contact e k.1)
  have rev := cf_other base (fun _ _ => Iff.rfl) (cf_sym seed opp)
  refine ⟨pure_back_frames.mpr rev,pure_back_criterion.mpr ⟨?_,e,o,_,rev⟩⟩
  intro H J a b
  exact (uc_common opp.1).mp ((pure_back_criterion.mp ok).1 H J
    ((cf_pairs seed opp).mp a) ((cf_pairs seed opp).mp b))

#print axioms pure_back_frames
#print axioms pure_back_criterion
#print axioms pure_back_flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
