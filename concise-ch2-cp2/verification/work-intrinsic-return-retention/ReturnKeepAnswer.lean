import ReturnKeepFill
import ReturnKeepMeasure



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


variable {L A B : X → X → X → Prop}


/-- Extend the incidences and one row. No new incidences are created. -/
def kp_answer (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop) :=
  FullReply (kp_seed Q e o) L ∧ Subtable (kp_seed Q e o) L ∧
    ∀ x y, Links L x y → Q x y

theorem kp_mark (w : Trial (kp_seed Q e o) a f c) : c=o ∧ a=e :=
  (w.1 e).resolve_left fun h => w.2.1 e
    (.inl ⟨o,e,.inl ⟨h.1,rfl⟩,fun _ => .inr ⟨rfl,rfl⟩⟩)

theorem kp_input (h : kp_answer Q e o L) :
    kp_keep (kp_seed Q e o) L ∧ Equivalent Q (Links (kp_seed Q e o)) := by
  have left (x y : X) (q : Q x y) : Links (kp_seed Q e o) x y :=
    .inl ⟨o,e,.inl ⟨q,rfl⟩,fun _ => .inr ⟨rfl,rfl⟩⟩
  exact ⟨⟨h.1,h.2.1,fun x y hit => left x y (h.2.2 x y hit)⟩,fun x y =>
    ⟨left x y,fun hit => h.2.2 x y (kp_inc h.2.1 x y hit)⟩⟩

theorem kp_accepted (st : Start Q e f o) :
    ∃ L, kp_answer Q e o L ∧ WholeComparison L ∧ Agree L (Dual Q e true) := by
  obtain ⟨L,h,g,w,_⟩ := kp_proper st
  have v := kp_seed_links (sx_table st).spine
  exact ⟨L,⟨h.1,h.2.1,fun x y k => (v x y).mpr (h.2.2 x y k)⟩,w,g⟩

/-- From a calibrated answer alone recover the missing geometry,
    including commutativity, and identify every cell of that answer. -/
theorem kp_recover (h : kp_answer Q e o L) (unit : ∀ z, ReadS L o o z → z=e) :
    (∃ f, Start Q e f o) ∧ Agree L (Dual Q e true) ∧ WholeComparison L := by
  obtain ⟨keep,v⟩ := kp_input h
  obtain ⟨⟨a,f,c,w,_,rfl⟩,_,_⟩ := h
  obtain ⟨rfl,rfl⟩ := kp_mark w
  have g := kp_expand w (kp_links keep) (fun y => keep.2.1 _ _ _ (w.1 y))
  have ab : Abelian (Links (kp_seed Q a c)) a f := kp_commute g
    (fun _ row => unit _ (kp_meter g row))
  have d := g.tests_iff.mp (g.recognized_iff.mpr ab)
  have st := dual_tests_start.mp (move_tests d v.reverse)
  exact ⟨⟨f,st⟩,kp_fill st,(datum_full (sx_dual st).1.datum).congr
    (fun x y z => (kp_fill st x y z).symm)⟩

theorem kp_meter_iff : dg_base Q e o ↔
    ∃ L, kp_answer Q e o L ∧ ∀ z, ReadS L o o z → z=e := by
  constructor
  · intro base
    obtain ⟨f,st⟩ := dg_start.mp base
    obtain ⟨L,h,w,_⟩ := kp_accepted st
    obtain ⟨a,_,_,r⟩ := comparison_one.mp w
    have row : ConstantRow L o e := fun x => h.2.1 _ _ _ (.inr ⟨rfl,rfl⟩)
    have eq := ((datum_sound r.datum).constant e row).2
    exact ⟨L,h,fun z k => (((dg_read r).1 o z).mp k).trans eq.symm⟩
  rintro ⟨L,h,one⟩
  exact dg_start.mpr (kp_recover h one).1

#print axioms kp_answer
#print axioms kp_mark
#print axioms kp_input
#print axioms kp_accepted
#print axioms kp_recover
#print axioms kp_meter_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
