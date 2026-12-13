import NativeSignedMeasuresMeeting
import NativeSignedMeasuresFixed
import NativeSignedMeasuresReadings

/-! Compare two starting criteria. The first uses just incidence and motions. In the second an origin reading has to reproduce a row. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Joint (Q : X → X → Prop) :=
  (∃ e f o, WeakSketch Q e f o) ∧ MeetCommute Q ∧ ∃ x, ContactUnit Q x

def Tested (Q : X → X → Prop) (e f o : X) (sign : Bool) :=
  WeakSketch Q e f o ∧ MeetCommute Q ∧ DiagonalTest Q e o sign

theorem joint_iff : Joint Q ↔ Admissible Q := by
  constructor
  · rintro ⟨⟨_,_,_,s⟩,c,h⟩
    exact ⟨⟨_,_,_,s⟩,(meet_commute_iff s.spine).mp c,h⟩
  rintro ⟨⟨_,_,_,s⟩,c,h⟩
  exact ⟨⟨_,_,_,s⟩,(meet_commute_iff s.spine).mpr c,h⟩

theorem tested_iff (sign : Bool) : Tested Q e f o sign ↔ Start Q e f o := by
  constructor
  · rintro ⟨s,c,d⟩
    exact ⟨s,(meet_commute_iff s.spine).mp c,(diagonal_test_iff s.spine sign).mp d⟩
  rintro ⟨s,c,h⟩
  exact ⟨s,(meet_commute_iff s.spine).mpr c,(diagonal_test_iff s.spine sign).mpr h⟩

theorem test_exists (sign : Bool) : Joint Q ↔ ∃ e f o, Tested Q e f o sign :=
  (joint_iff.trans has_start).trans (exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => (tested_iff sign).symm)

theorem start_quadrance (sign : Bool) :
    Start Q e f o ↔ WeakSketch Q e f o ∧ MeetCommute Q ∧ quadrance Q e sign o o o := by
  constructor
  · rintro ⟨s,c,v⟩
    exact ⟨s,(meet_commute_iff s.spine).mpr c,(origin_normal s.spine sign).2.1.mpr v⟩
  rintro ⟨s,c,v⟩
  exact ⟨s,(meet_commute_iff s.spine).mp c,(origin_normal s.spine sign).2.1.mp v⟩

theorem repivot_reading (h : Pointed Q e) (v : Flow.Channel Q e A) (x : X) :
    (Pointed Q x ↔ MissingDiagonal (NegativeQ A) x ∧ DistinctAxis Q x) ∧
    (Pointed Q x ↔ MissingDiagonal (NegativeT A) x ∧ DistinctAxis Q x) := by
  have r := (eligible_iff.mpr h).1
  have t : Pointed Q x ↔ ContactUnit Q x ∧ DistinctAxis Q x :=
    ⟨fun k => (eligible_iff.mpr k).2,fun k => eligible_iff.mp ⟨r,k⟩⟩
  have w := read_boundary h v x
  exact ⟨t.trans (and_congr w.1.symm Iff.rfl),t.trans (and_congr w.2.symm Iff.rfl)⟩

#print axioms Joint
#print axioms Tested
#print axioms joint_iff
#print axioms tested_iff
#print axioms test_exists
#print axioms start_quadrance
#print axioms repivot_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
