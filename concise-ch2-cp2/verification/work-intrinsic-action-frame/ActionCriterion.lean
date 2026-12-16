import ActionMeeting
import ActionMeetBack
import ActionRestored

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ActionFrame
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

/- The response has to contain one incidence. No starting mark
   or dynamics on the response is part of the test. -/
def Active (K : X → X → X → Prop) (e f o : X) :=
  Focus K e o ∧ RawSwap K e f ∧ OrbitEquation K e f o ∧
  ∀ U, MotionTest.Trace (Links K) e U → ∃ x y, Links (Redo K e U) x y

theorem local_return (focus : Focus K e o) (sw : RawSwap K e f)
    (eq : OrbitEquation K e f o) : ReturnsAt K e f o :=
  orbit_criteria_iff.mp ⟨focused_frame focus sw,
    separates (C:=JointStop K e f o) focus eq sw,eq⟩

theorem reach (r : ReturnsAt K e f o) (focus : Focus K e o)
    (h : ∀ U, MotionTest.Trace (Links K) e U → ∃ x y, Links (Redo K e U) x y) :
    Fibres.Meets (Links K) e f := by
  have d := r.source.diagonal.tests
  refine ⟨?_,fun _ _ => coverage r focus,(germ_iff r).mp (regular r focus)⟩
  intro U run
  obtain ⟨_,_,edge⟩ := h U ((trace_iff d).mpr ((axis_run d).mpr run))
  exact link_hit r edge

theorem criterion (K : X → X → X → Prop) :
    Active K e f o ↔ ReturnsAt K e f o ∧ Fibres.Meets (Links K) e f := by
  constructor
  · rintro ⟨h,sw,eq,live⟩
    have r := local_return h sw eq
    exact ⟨r,reach r h live⟩
  rintro ⟨r,m⟩
  refine ⟨focus_of_meets r m,r.rawSwap,r.2,fun U tr => ?_⟩
  obtain ⟨_,_,w⟩ := continues r m tr
  exact (trace_contrast w).1

theorem active_frame : Active K e f o ↔ Fibres.FrameTest K e f o :=
  (ActionFrame.criterion K).trans frame_returns.symm

theorem active_again (K : X → X → X → Prop) :
    Active K e f o ↔ Focus K e o ∧ RawSwap K e f ∧ OrbitEquation K e f o ∧
      ∀ U, MotionTest.Trace (Links K) e U → ∃ j V, MotionTest.Trace (Links (Redo K e U)) j V := by
  constructor
  · intro a
    obtain ⟨r,h⟩ := (ActionFrame.criterion K).mp a
    exact ⟨a.1,a.2.1,a.2.2.1,fun _ => continues r h⟩
  rintro ⟨h,sw,eq,next⟩
  have r := local_return h sw eq
  exact (ActionFrame.criterion K).mpr ⟨r,meets r h next⟩

#print axioms local_return
#print axioms reach
#print axioms criterion
#print axioms active_frame
#print axioms active_again

end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
