import ReturnBareStep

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

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

/-- The source of a step into the distinguished label can itself
    be reached from the reference by a simultaneous motion. -/
def ws_motion (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  ∃ k G, M k o ∧ pmv_pair Q G G ∧ G e k

theorem ws_motion_at (b : cpx_base Q e o M) (ko : M k o) :
    ent_same Q e e k k ↔ ∃ G, pmv_pair Q G G ∧ G e k := by
  obtain ⟨_,step,f,D,q,d,r,turn⟩ := pmx_restore b
  have zero := (ent_facts b).1
  have ke := (step.2.2 _ _ ko).resolve_right (fun ⟨t,_,ot⟩ => zero t ot)
  have rk := rcl_pin b step q d r turn ko ke (fun t _ => zero t)
  exact sgl_unit b rk ke

/-- One such motion suffices. Every source returning to the
    distinguished label then has the full equality of readings. -/
theorem ws_motion_iff (b : cpx_base Q e o M) : ws_motion Q e o M ↔ rg_recur Q M := by
  obtain ⟨_,step,_⟩ := pmx_restore b
  constructor
  · rintro ⟨k,G,ko,p,ek⟩
    have ke := (step.2.2 _ _ ko).resolve_right
      (fun ⟨t,_,ot⟩ => (ent_facts b).1 t ot)
    exact (ent_diagonal b).mpr ⟨G,p,k,ek,ke⟩
  intro r
  obtain ⟨k,ko⟩ := step.1.2.1 o
  obtain ⟨G,p,ek⟩ := (ws_motion_at b ko).mp ((sgl_calibrate b).mp r k ko)
  exact ⟨k,G,ko,p,ek⟩

theorem ws_motion_all (b : cpx_base Q e o M) :
    ws_motion Q e o M ↔ ∀ k, M k o → ∃ G, pmv_pair Q G G ∧ G e k :=
  ((ws_motion_iff b).trans (sgl_calibrate b)).trans
    ⟨fun h k ko => (ws_motion_at b ko).mp (h k ko),
      fun h k ko => (ws_motion_at b ko).mpr (h k ko)⟩

#print axioms ws_motion
#print axioms ws_motion_at
#print axioms ws_motion_iff
#print axioms ws_motion_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
