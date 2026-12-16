import ReturnPureBackFlip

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

/-- Recover the literal condition on the original carrier. Every chart
    and every choice of polarity allowed by the response law is covered. -/
theorem pure_back
    (build : ∀ {Z : Type} {P : Z → Z → Prop} {i j z : Z},
      Start P i j z → cor_roots P i j →
        sgl_frame P i z (IntrinsicSum P i) ∧ Concise.ContactInput.datum P)
    (sol : rf_solution Q e K L) : Concise.ContactInput.datum Q := by
  obtain ⟨dist,Y,R,G,E,O,A,side,de,law,exactA,_,_⟩ := sol
  obtain ⟨F,st⟩ := ev_forward (rf_forward law).1
  obtain ⟨fr,ok⟩ := build st (cor_full law st)
  rcases side with d|d
  · obtain ⟨o,dz⟩ := d.right O
    exact pure_back_transport d.flip de dz dist fr ok
  obtain ⟨o,dz⟩ := d.right O
  have rev : Bridge Q (po_flip R O) G :=
    ⟨d.left,d.right,fun x y => (d.edge x y).trans (pure_lift_cycle st exactA _ _).symm⟩
  obtain ⟨b,c⟩ := pure_back_flip st fr ok
  exact pure_back_transport rev.flip de dz dist b c

#print axioms pure_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
