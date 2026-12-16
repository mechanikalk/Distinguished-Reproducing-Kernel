import ReturnLogic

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

namespace SymReturn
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


variable {F : X → X → X} {P : X → X → Prop}

/- Pointwise equivalent incidences retain the same trace, including
   its state type, initial state, transitions, emissions and mates. -/
theorem trace_along (a : Equivalent Q P) (h : MotionTest.Trace Q e U) :
    MotionTest.Trace P e U := by
  obtain ⟨⟨i,j,s,b,pr⟩,fast,Z,init,next,emit,mate,pair,run⟩ := h
  refine ⟨⟨i,j,(a.star e i j).mp s,(a i j).mp b,(printed_transfer a e i U).mp pr⟩,
    (fast_transfer a e U).mp fast,Z,init,next,emit,mate,
    fun z => (a.star e _ _).mp (pair z),?_⟩
  intro n mn x
  apply Iff.trans (run n ((a.mark e n).mpr mn) x)
  exact exists_congr fun z => and_congr (a.recursion (fun _ _ _ => Iff.rfl) e init n z) Iff.rfl

theorem trace_on_agree (_r : ReturnsAt (Entries F) e f o) (eq : Agree (Entries F) L) :
    MotionTest.Trace (Links (Entries F)) e U ↔ MotionTest.Trace (Links L) e U := by
  have a : Equivalent (Links (Entries F)) (Links L) :=
    fun x y => or_congr (eq.edges x y) (eq.edges y x)
  exact ⟨trace_along a,trace_along a.reverse⟩

/- A new trace at any point has to display an actual incidence.
   This forces a meeting for the old readout. -/
theorem next_hit (r : ReturnsAt K e f o)
    (h : MotionTest.Trace (Links (Redo K e U)) j V) :
    ∃ z, Intersects (Links K) e U z := by
  obtain ⟨_,_,_,b,_⟩ := h.1
  exact link_hit r b

theorem current_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U) :
    let K := Entries F
    let S := Redo K e U
    MotionTest.Trace (Links S) e U ↔ Agree K S :=
  ⟨fun h => back_on_hit r cp read (next_hit r h),
   fun eq => (trace_on_agree r eq).mp ((readout_iff F r).mp read)⟩

theorem next_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U) :
    let K := Entries F
    let S := Redo K e U
    (∃ j V, MotionTest.Trace (Links S) j V) ↔ Agree K S :=
  ⟨fun ⟨_,_,h⟩ => back_on_hit r cp read (next_hit r h),
   fun eq => ⟨e,U,(current_iff F r cp read).mpr eq⟩⟩

#print axioms trace_along
#print axioms trace_on_agree
#print axioms next_hit
#print axioms current_iff
#print axioms next_iff

end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
