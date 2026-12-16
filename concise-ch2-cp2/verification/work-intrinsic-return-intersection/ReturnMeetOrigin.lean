import ReturnMeetException
import ReturnMeetStationary

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- The exception must have no contacts. A contact there would force
the impossible stationary frame or make it the unique isolated loop. -/
theorem mt_origin (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o) : Origin Q o := by
  obtain ⟨_,_,_,_,_,test⟩ := turns.2
  have loc := fun a r => (co_axis test a r).imp id And.left
  obtain ⟨_,miss,_,fixed⟩ := mt_exception sym step free turns loc
  intro t ot
  have move := mt_not_still sym step free ⟨t,ot⟩ turns miss
  exact mt_moving sym step turns loc fixed move t ot

/-- A single point witnesses the old intersection condition simultaneously
for every pair of directions. It is also the unique empty row. -/
theorem mt_intersection (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o) :
    (∀ x, Origin Q x ↔ x=o) ∧ ∀ x y, Radial Q x o ∧ Radial Q y o := by
  have zero := mt_origin sym step free turns
  obtain ⟨_,_,_,_,_,test⟩ := turns.2
  refine ⟨?_,fun _ _ => ⟨zero_axis zero,zero_axis zero⟩⟩
  intro x
  refine ⟨?_,fun eq => eq.symm ▸ zero⟩
  intro empty
  rcases co_axis test x (zero_axis empty) with eq|⟨⟨_,_,p,ex⟩,_⟩
  · exact eq
  exact (ex_live_e sym step ((sc_origin p ex).mpr empty)).elim

theorem mt_stage (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o) : co_stage Q e o := by
  obtain ⟨_,_,_,_,_,test⟩ := turns.2
  exact ⟨sym,mt_origin sym step free turns,⟨M,step⟩,turns.1,co_axis test⟩

theorem mt_initial (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o) : ct_axis Q e o := by
  have st := mt_stage sym step free turns
  obtain ⟨_,_,_,_,_,test⟩ := turns.2
  obtain ⟨_,_,r,se,ek,pin⟩ := co_ref test (mt_ne step free)
  have ne := ex_live_e sym step
  obtain ⟨f,nf,fe,_⟩ := er_last r ne se
  have ef := co_reverse st ne fe
  exact ⟨⟨_,sc_layer (sc_twice Q e),⟨f,nf,ef,fe⟩,co_one_time st r se ek pin⟩,co_axis test⟩

#print axioms mt_origin
#print axioms mt_intersection
#print axioms mt_stage
#print axioms mt_initial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
