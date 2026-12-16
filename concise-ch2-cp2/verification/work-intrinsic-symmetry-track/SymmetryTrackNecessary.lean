import BinaryReturnEntry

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

theorem sn_build (s : Start Q e f o) :
    ReturnsAt (Build Q e f o) e f o ∧ Equivalent Q (Links (Build Q e f o)) := by
  have a := (start_iff.mp s).realizes
  have r := datum_returns_at a.1
  exact ⟨r,fun x y => (a.2 x y).trans (r.expand.edges x y).symm⟩

/-- A single slide works for every predecessor of the origin. -/
theorem sn_start (s : Start Q e f o) :
    (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧
      (∃ M, Slide Q f M ∧ M o e ∧ ∀ x, M x o → Q x e) ∧
      (∀ x, br_axis Q e x) ∧ rl_patch Q e f ∧ rl_once Q e o := by
  obtain ⟨r,eq⟩ := sn_build s
  have p := (start_iff.mp s).realizes.spine
  obtain ⟨M,m,oe⟩ := (rl_productive r.read (ob_all r)).slides
  exact ⟨fun _ _ => p.symmetric,p.thin,p.origin,
    ⟨M,bn_move_slide eq.reverse m,oe,
      fun x xo => (eq x e).mpr ((compact_link r).mp (lg_predecessor r m oe xo))⟩,
    br_all_axes p,(bn_move_patch eq e f).mpr (rl_patch_of r),
    (bn_move_once eq e o).mpr (rl_once_of r)⟩

theorem sn_align (s : Start Q e f o) :
    ∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y := by
  obtain ⟨r,eq⟩ := sn_build s
  intro x
  obtain ⟨y,D,m,xy,ay⟩ := r.rawOrient x
  exact ⟨y,D,bn_move_symmetry eq.reverse
    ⟨m.1,m.2.1,fun a b => rl_all_read r (m.2.2 a b)⟩,xy,(aligned_change eq e y).mpr ay⟩

theorem sn_joint (s : Start Q e f o) :
    ∀ x y, Same Q e x y → Same Q f x y → SameRow Q x y :=
  fun _ _ a b => (start_iff.mp s).realizes.spine.separate a b

#print axioms sn_build
#print axioms sn_start
#print axioms sn_align
#print axioms sn_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

