import ReturnSingleUnit
import ReturnStillImpossible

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
/-- The explicit asymmetric entry and the diagonal motion can both be
discarded. Compare self-readings only at the two ends of a double step
through the designated origin. -/
theorem sgl_metric :
    ent_frame Q e o M ↔ ent_base Q e o M ∧
      ∀ k, M k o → ent_same Q e e k k := by
  apply ent_marked.trans
  have eq := ent_base_iff.trans (still_base (Q:=Q) (e:=e) (o:=o) (M:=M))
  exact ⟨fun ⟨b,r⟩ => ⟨eq.mpr b,(sgl_calibrate b).mp r⟩,
    fun ⟨h,q⟩ => ⟨eq.mp h,(sgl_calibrate (eq.mp h)).mpr q⟩⟩

theorem sgl_direction (h : ent_base Q e o M)
    (test : ∀ k, M k o → ent_same Q e e k k) :
    (∃ t, ¬ ent_same Q e t t e) ∧ (∃ G, pmv_pair Q G G ∧ Chain G Q e e) :=
  (sgl_metric.mpr ⟨h,test⟩).2.2.2

theorem sgl_moving (h : ent_base Q e o M) :
    ¬ rb_still Q e ∧ Origin Q o ∧ ∀ A, pmx_map Q A → Generation.Parallel Q A := by
  have b := ent_base_iff.mp h
  obtain ⟨p,all⟩ := still_read b
  exact ⟨still_impossible b,(ent_facts p).1,all⟩

#print axioms sgl_metric
#print axioms sgl_direction
#print axioms sgl_moving
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
