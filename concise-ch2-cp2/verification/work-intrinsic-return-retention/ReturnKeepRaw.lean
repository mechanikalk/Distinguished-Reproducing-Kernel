import ReturnKeepReframe
import ReturnKeepFree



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


/-- The reply is itself an expansion. A further incidence recurrence
    suffices to make every productive frame on it select the same
    kernel, without checking any of those frames in advance. -/
theorem kp_after (g : Expansion (Links K) L e f o (JointStop K e f o))
    (v : Equivalent (Links K) (Links L)) (s : FullReply L A)
    (next : Equivalent (Links L) (Links A)) :
    Start (Links K) e f o ∧ ∀ B, FullReply L B → Agree B (Dual (Links K) e true) := by
  have un := kp_unit g v s next
  have ab : Abelian (Links K) e f := kp_commute g un
  have d := g.tests_iff.mp (g.recognized_iff.mpr ab)
  have roles {x y : X} (h : Role L x y) : SameRow (Links L) x y := kp_roles s next h
  have probes : PreservesProbes (Links L) L :=
    fun x y i j h => g.probes x y i j (probes_under v.reverse h)
  have edge : Equivalent (Links L) (KernelEdges L) :=
    fun x y => (v x y).symm.trans (g.edges x y)
  refine ⟨dual_tests_start.mp d,?_⟩
  rintro B ⟨a,j,c,w,t,rfl⟩
  have co := g.spine.pin ((v.origin c).mpr w.2.1)
  subst c
  have ae := un _ w.1
  subst a
  have st := kp_rebase (move_tests d v) w t
  have b := dual_tests_start.mpr st
  have val := kp_read w st roles (fun _ =>
    table_return_iff b.1.geometry.spine b.1.geometry.anchor edge probes)
  exact fun x y z => (val x y z).trans (v.dual e true x y z).symm

/-- Begin with any ternary relation. No unit, seed, geometry,
    functional evaluation, or inclusion of tables is supplied. -/
theorem kp_raw (r : FullReply K L) (s : FullReply L A)
    (v : Equivalent (Links K) (Links L)) (next : Equivalent (Links L) (Links A)) :
    ∃ e f o, Start (Links K) e f o ∧ ConstantRow K o e ∧
      (∀ x z, ConstantRow L x z ↔ x=o ∧ z=e) ∧
      (∀ x y, ∃ z, L x y z ∧ ∀ t, L x y t → t=z) ∧
      ∀ B, FullReply L B → Agree B (Dual (Links K) e true) := by
  have row : ∃ a c, ConstantRow L c a := by
    obtain ⟨a,_,c,w,_,_⟩ := s
    exact ⟨a,c,w.1⟩
  obtain ⟨a,c,row⟩ := row
  obtain ⟨e,f,o,w,_,rfl⟩ := r
  have g := kp_free_expand w v row
  obtain ⟨st,all⟩ := kp_after g v s next
  have un := kp_unit g v s next
  refine ⟨e,f,o,st,w.1,?_,?_,all⟩
  · intro x z
    constructor
    · intro h
      have zx : x=o := by
        apply g.spine.pin
        intro y hit
        have zo := kp_functional w g un _ _ _ _ (h y) ((g.zero_label x y).mp hit)
        exact g.spine.origin x (links_swap ((g.zero_label x o).mpr (zo ▸ h o)))
      subst x
      exact ⟨rfl,un _ h⟩
    rintro ⟨rfl,rfl⟩
    exact g.unit
  intro x y
  obtain ⟨z,cell⟩ := kp_total g x y
  exact ⟨z,cell,fun _ k => kp_functional w g un _ _ _ _ k cell⟩

#print axioms kp_after
#print axioms kp_raw
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
