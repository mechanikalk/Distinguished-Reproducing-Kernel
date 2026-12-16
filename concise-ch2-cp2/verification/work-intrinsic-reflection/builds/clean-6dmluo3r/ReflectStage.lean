import ReflectStable
import ReflectCell
import ReflectMatch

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- Package the operation with the data needed for the next pass.
   No matching or completion premise enters the recursion. -/
def Stage := Sigma fun X : Type =>
  {a : (X → X → X) × X × X × X // LocalReturn a.1 a.2.1 a.2.2.1 a.2.2.2}

def start (F : X → X → X) (h : LocalReturn F e f o) : Stage :=
  ⟨X,⟨⟨F,e,f,o⟩,h⟩⟩

def advance (s : Stage) : Stage :=
  let F := s.2.val.1
  let r := (local_iff F).mp s.2.property
  start (flag_function F r) ((local_iff _).mpr (lift_return F r))

noncomputable def tower (s : Stage) : Nat → Stage :=
  Nat.rec (motive:=fun _ => Stage) s (fun _ => advance)

def matched (s : Stage) :=
  Matching (Links (Entries s.2.val.1)) s.2.val.2.1 s.2.val.2.2.1

theorem advance_matching (s : Stage) : matched (advance s) ↔ matched s :=
  lift_matching s.2.val.1 ((local_iff _).mp s.2.property)

theorem advance_stable (s : Stage) : StableEquality (advance s).1 ↔ StableEquality s.1 :=
  stable_flag ((local_iff _).mp s.2.property).source.diagonal.tests.1.geometry.spine

theorem advance_whole (s : Stage) : WholeComparison (Entries s.2.val.1) :=
  comparison_one.mpr ⟨_,_,_,(local_iff _).mp s.2.property⟩

theorem at_stage (s : Stage) (n : Nat) :
    let t := tower s n
    LocalReturn t.2.val.1 t.2.val.2.1 t.2.val.2.2.1 t.2.val.2.2.2 ∧
    WholeComparison (Entries t.2.val.1) ∧ (matched t ↔ matched s) ∧
    (StableEquality t.1 ↔ StableEquality s.1) := by
  induction n with
  | zero => exact ⟨s.2.property,advance_whole s,Iff.rfl,Iff.rfl⟩
  | succ n ih =>
    let v := tower s n
    exact ⟨(advance v).2.property,advance_whole (advance v),
      (advance_matching v).trans ih.2.2.1,(advance_stable v).trans ih.2.2.2⟩

#print axioms Stage
#print axioms start
#print axioms advance
#print axioms matched
#print axioms advance_matching
#print axioms advance_stable
#print axioms advance_whole
#print axioms at_stage
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
