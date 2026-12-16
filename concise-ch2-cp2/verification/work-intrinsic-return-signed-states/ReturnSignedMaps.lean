import ReturnSignedExtend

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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {G G' : (X → Prop) → X → Prop}

theorem sd_maps_add (s : Start Q e f o) (g : sd_map Q e f (mc_state Q e f) G) (j : sd_map Q e f (mc_state Q e f) G') :
    sd_map Q e f (mc_state Q e f) (fun U => mc_sum Q e f (G U) (G' U)) := by
  refine ⟨fun u => mc_sum_state s (g.1 u) (j.1 u),?_⟩
  intro U V W u v w eq
  exact sd_trans (sd_shuffle s (g.1 u) (j.1 u) (g.1 v) (j.1 v))
    (sd_add (g.2 u v w eq) (j.2 u v w eq))

theorem sd_maps_comp (g : sd_map Q e f (mc_state Q e f) G) (j : sd_map Q e f (mc_state Q e f) G') :
    sd_map Q e f (mc_state Q e f) (fun U => G' (G U)) :=
  ⟨fun u => j.1 (g.1 u), fun u v w eq => j.2 (g.1 u) (g.1 v) (g.1 w) (g.2 u v w eq)⟩

theorem sd_maps_id : sd_map Q e f (mc_state Q e f) (fun U => U) := ⟨fun u => u,fun _ _ _ eq => eq⟩

theorem sd_maps_congr (s : Start Q e f o) (g : sd_map Q e f (mc_state Q e f) G) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (eq : sd_eq U V) : sd_eq (G U) (G V) := by
  have z := (pm_zero_pos s).1
  have ez : sd_eq (mc_sum Q e f U (mc_point Q e f o)) U := fun _ => mc_sum_zero s u
  exact sd_trans (sd_symm (g.2 u z u ez)) (g.2 u z v (sd_trans ez eq))

theorem sd_transport (g : sd_map Q e f (mc_state Q e f) G)
    (same : ∀ {A}, mc_state Q e f A → sd_eq (G A) (G' A)) : sd_map Q e f (mc_state Q e f) G' := by
  refine ⟨fun u => sd_state (g.1 u) (same u),?_⟩
  intro U V W u v w eq
  exact sd_trans (sd_add (sd_symm (same u)) (sd_symm (same v)))
    (sd_trans (g.2 u v w eq) (same w))

theorem sd_maps_cone (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U) :
    sd_map Q e f (mc_pos Q e f o) (pm_mul Q e f o U) := by
  refine ⟨fun v => (pm_pos s u v).1,?_⟩
  intro A B C a b _ eq
  intro x
  exact (pm_sum_congr (fun _ => pm_comm s) (fun _ => pm_comm s) x).trans
    ((pm_distrib h s a b u).symm.trans
      ((pm_congr eq (fun _ => Iff.rfl) x).trans (pm_comm s)))

theorem sd_maps_axis (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) :
    sd_map Q e f (mc_pos Q e f o) (fun A => sd_extend Q e f o (pm_mul Q e f o A) U) := by
  have ext : ∀ {A}, mc_pos Q e f o A → sd_map Q e f (mc_state Q e f) (sd_extend Q e f o (pm_mul Q e f o A)) :=
    fun a => sd_extend_map h s nh (sd_maps_cone h s a)
  refine ⟨fun a => (ext a).1 u,?_⟩
  intro A B C a b c eq
  apply sd_unique h s nh (sd_maps_add s (ext a) (ext b)) (ext c) _ u
  intro D d
  have ac := sd_agree h s nh (sd_maps_cone h s a) d
  have bc := sd_agree h s nh (sd_maps_cone h s b) d
  have cc := sd_agree h s nh (sd_maps_cone h s c) d
  have dist : sd_eq (mc_sum Q e f (pm_mul Q e f o A D) (pm_mul Q e f o B D)) (pm_mul Q e f o C D) :=
    fun x => (pm_distrib h s a b d).symm.trans (pm_congr eq (fun _ => Iff.rfl) x)
  exact sd_trans (sd_add ac bc) (sd_trans dist (sd_symm cc))

/-- Extend the recovered product first in the second slot, then in the first. -/
def sd_mul (Q : X → X → Prop) (e f o : X) (U V : X → Prop) :=
  sd_extend Q e f o (fun A => sd_extend Q e f o (pm_mul Q e f o A) V) U

#print axioms sd_maps_add
#print axioms sd_maps_comp
#print axioms sd_maps_id
#print axioms sd_maps_congr
#print axioms sd_transport
#print axioms sd_maps_cone
#print axioms sd_maps_axis
#print axioms sd_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
