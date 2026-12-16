import ReturnKeepAnswer
import ReturnKeepReframe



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


/-- Any productive trial on the seed can reframe the recovered chart.
    The trial can choose its own marks. -/
theorem kp_reframe (st : Start Q e f o) (w : Trial (kp_seed Q e o) e j o)
    (s : Productive (kp_seed Q e o) e j o) : Start Q e j o := by
  have h := dual_tests_start.mpr st
  have eq := kp_seed_links (sx_table st).spine
  have d := move_tests h eq
  exact dual_tests_start.mp (move_tests (dual_tests_start.mpr (kp_rebase d w s)) eq.reverse)

/-- Once the geometry has been recovered, every full reply has the
    same labels. No retention or calibration is requested of a rival. -/
theorem kp_every (base : dg_base Q e o) (r : FullReply (kp_seed Q e o) L) :
    Agree L (Dual Q e true) := by
  obtain ⟨f,st⟩ := dg_start.mp base
  obtain ⟨a,j,c,w,s,rfl⟩ := r
  obtain ⟨rfl,rfl⟩ := kp_mark w
  exact kp_fill (kp_reframe st w s)

theorem kp_every_accepted (base : dg_base Q e o) (r : FullReply (kp_seed Q e o) L) :
    kp_answer Q e o L ∧ WholeComparison L ∧
    (∀ a, dg_uniform L a ↔ a=e) ∧ Agree (sh_table L) (Dual Q e false) := by
  obtain ⟨f,st⟩ := dg_start.mp base
  obtain ⟨k,v,_⟩ := sx_dual st
  have g := kp_every base r
  have w := (datum_full k.datum).congr (L:=L) (fun x y z => (g x y z).symm)
  have old : Subtable (kp_seed Q e o) L := fun x y z t => (g x y z).mpr (kp_seed_old st _ _ _ t)
  have back := fun x y h => (v x y).mpr ((kp_link_eq g x y).mp h)
  obtain ⟨a,i,c,d⟩ := comparison_one.mp w
  have row : ConstantRow L o e := fun y => old o y e (.inr ⟨rfl,rfl⟩)
  have ae := ((datum_sound d.datum).constant _ row).2
  subst a
  exact ⟨⟨r,old,back⟩,w,dg_uniform_iff d,fun x y z => (sh_congr g x y z).trans
    ((sh_exact k x y z).trans (v.dual e false x y z).symm)⟩

#print axioms kp_reframe
#print axioms kp_every
#print axioms kp_every_accepted
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
