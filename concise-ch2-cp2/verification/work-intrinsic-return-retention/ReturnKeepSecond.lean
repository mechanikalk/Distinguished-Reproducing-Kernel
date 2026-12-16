import ReturnKeepAnswer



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


theorem kp_seen (h : kp_answer Q e o L) : Equivalent Q (Links L) :=
  fun x y => ((kp_input h).2 x y).trans (kp_links (kp_input h).1 x y)

/-- One further incidence comparison replaces the unit test. It need
    not assume any inclusion between the second and first replies. -/
theorem kp_again (h : kp_answer Q e o L) (s : FullReply L A)
    (same : Equivalent Q (Links A)) : dg_base Q e o := by
  have next : Equivalent (Links L) (Links A) :=
    fun x y => (kp_seen h x y).symm.trans (same x y)
  obtain ⟨keep,v⟩ := kp_input h
  obtain ⟨a,f,c,w,g⟩ := kp_reply keep
  obtain ⟨rfl,rfl⟩ := kp_mark w
  have un := kp_unit g (kp_links keep) s next
  have ab : Abelian (Links (kp_seed Q a c)) a f := kp_commute g un
  have d := g.tests_iff.mp (g.recognized_iff.mpr ab)
  exact dg_start.mpr ⟨f,dual_tests_start.mp (move_tests d v.reverse)⟩

theorem kp_twice : dg_base Q e o ↔
    ∃ L A, kp_answer Q e o L ∧ FullReply L A ∧ Equivalent Q (Links A) := by
  refine ⟨?_,fun ⟨_,_,h,s,v⟩ => kp_again h s v⟩
  intro base
  obtain ⟨f,st⟩ := dg_start.mp base
  obtain ⟨L,h,w,_⟩ := kp_accepted st
  obtain ⟨A,a,_⟩ := one_reply.mp w
  exact ⟨L,A,h,a,fun x y => (kp_seen h x y).trans (kp_link_eq (MatchesAll.same w a) x y)⟩

theorem kp_twice_old : dg_base Q e o ↔ ∃ L A, kp_answer Q e o L ∧ kp_keep L A := by
  constructor
  · intro base
    obtain ⟨f,st⟩ := dg_start.mp base
    obtain ⟨L,h,w,_⟩ := kp_accepted st
    obtain ⟨A,a,_⟩ := one_reply.mp w
    exact ⟨L,A,h,kp_retain w a⟩
  rintro ⟨L,A,h,t⟩
  exact kp_again h t.1 (fun x y => (kp_seen h x y).trans (kp_links t x y))

#print axioms kp_seen
#print axioms kp_again
#print axioms kp_twice
#print axioms kp_twice_old
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
