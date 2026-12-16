import ReturnKeepForward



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


theorem kp_whole (r : FullReply K L) (same : Agree K L) : WholeComparison K := by
  obtain ⟨e,f,o,w,_,rfl⟩ := r
  exact comparison_one.mpr ⟨e,f,o,w,same⟩

theorem kp_retain (w : WholeComparison K) (r : FullReply K L) : kp_keep K L := by
  have g := MatchesAll.same w r
  exact ⟨r,fun x y z => (g x y z).mp,
    kp_inc (K:=L) (L:=K) (fun x y z => (g x y z).mpr)⟩

/-- A populated answer in every input cell and one retained reply
    suffice once a further reply respects incidence. The further
    reply need not be assumed to retain the labels. -/
theorem kp_whole_iff : WholeComparison K ↔
    (∀ x y, ∃ z, K x y z) ∧ ∃ L A, kp_keep K L ∧ FullReply L A ∧
      Equivalent (Links L) (Links A) := by
  constructor
  · intro w
    obtain ⟨_,_,_,r⟩ := comparison_one.mp w
    obtain ⟨L,l,_⟩ := one_reply.mp w
    have wl := (w.fold l).1
    obtain ⟨A,a,_⟩ := one_reply.mp wl
    exact ⟨Escape.table_value r,L,A,kp_retain w l,a,kp_links (kp_retain wl a)⟩
  rintro ⟨all,L,A,h,s,eq⟩
  exact kp_whole h.1 (kp_exact h s eq all)

/-- The choice of the second axis drops out of commutativity. -/
theorem kp_order (p : Spine Q e f o) (s : Spine M e j o) (v : Equivalent Q M)
    (ab : Abelian Q e f) : Abelian M e j := by
  have l := p.incidence.projective_times p.moves
  have r := s.incidence.projective_times s.moves
  intro x y z h
  exact (r _ _ _).mp ((v.times e _ _ _).mp ((l _ _ _).mpr
    (ab ((l _ _ _).mp ((v.times e _ _ _).mpr ((r _ _ _).mpr h))))))

/-- Partial initial tables are allowed. Two successive replies suffice.
    The first one fills every cell, and the second adds no labels. -/
theorem kp_converge (h : kp_keep K L) (s : kp_keep L A) :
    WholeComparison L ∧ Agree L A := by
  obtain ⟨e,f,o,w,g⟩ := kp_reply h
  obtain ⟨a,b,c,w',g'⟩ := kp_reply s
  have eq := kp_links h
  have ab : Abelian (Links K) e f := kp_commute g (kp_unit g eq s.1 (kp_links s))
  have co := g.spine.pin ((eq.origin c).mpr w'.2.1)
  subst c
  have ae := kp_unique h s.1 (kp_links s) _ _ _ _ (w'.1 e) (g.unit e)
  subst a
  have order : Abelian (Links L) e b := kp_order g.spine g'.spine eq ab
  have un (z : X) (row : ConstantRow A o z) : z=e :=
    (panel_pin_iff g'.spine).mpr order z ((g'.origin_loop e z).mp (row e))
  have ag : Agree L A := by
    intro x y z
    refine ⟨s.2.1 x y z,?_⟩
    intro cell
    obtain ⟨u,k⟩ := kp_complete h x y
    exact kp_functional w' g' un _ _ _ _ (s.2.1 _ _ _ k) cell ▸ k
  exact ⟨kp_whole s.1 ag,ag⟩

#print axioms kp_whole
#print axioms kp_retain
#print axioms kp_whole_iff
#print axioms kp_order
#print axioms kp_converge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
