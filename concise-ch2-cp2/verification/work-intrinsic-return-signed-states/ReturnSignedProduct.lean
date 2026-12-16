import ReturnSignedMaps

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

theorem sd_right (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (v : mc_state Q e f V) :
    sd_map Q e f (mc_state Q e f) (fun U => sd_mul Q e f o U V) :=
  sd_extend_map h s nh (sd_maps_axis h s nh v)

theorem sd_product (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) : mc_state Q e f (sd_mul Q e f o U V) :=
  (sd_right h s nh v).1 u

theorem sd_restrict (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_pos Q e f o U) (v : mc_state Q e f V) :
    sd_eq (sd_mul Q e f o U V) (sd_extend Q e f o (pm_mul Q e f o U) V) :=
  sd_agree h s nh (sd_maps_axis h s nh v) u

theorem sd_positive (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) : sd_eq (sd_mul Q e f o U V) (pm_mul Q e f o U V) :=
  sd_trans (sd_restrict h s nh u v.1) (sd_agree h s nh (sd_maps_cone h s u) v)

theorem sd_left (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) : sd_map Q e f (mc_state Q e f) (sd_mul Q e f o U) := by
  refine ⟨fun v => sd_product h s nh u v,?_⟩
  intro A B C a b c eq
  apply sd_unique h s nh (sd_maps_add s (sd_right h s nh a) (sd_right h s nh b))
    (sd_right h s nh c) _ u
  intro D d
  have m := sd_extend_map h s nh (sd_maps_cone h s d)
  exact sd_trans (sd_add (sd_restrict h s nh d a) (sd_restrict h s nh d b))
    (sd_trans (m.2 a b c eq) (sd_symm (sd_restrict h s nh d c)))

theorem sd_comm (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) : sd_eq (sd_mul Q e f o U V) (sd_mul Q e f o V U) := by
  apply sd_unique h s nh (sd_right h s nh v) (sd_left h s nh v) _ u
  intro A a
  apply sd_unique h s nh (sd_left h s nh a.1) (sd_right h s nh a.1) _ v
  intro B b
  exact sd_trans (sd_positive h s nh a b)
    (sd_trans (fun _ => pm_comm s) (sd_symm (sd_positive h s nh b a)))

theorem sd_congr (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (i : sd_eq U W) (j : sd_eq V Z) :
    sd_eq (sd_mul Q e f o U V) (sd_mul Q e f o W Z) :=
  sd_trans (sd_maps_congr (G:=fun A => sd_mul Q e f o A V) s (sd_right h s nh v) u (sd_state u i) i)
    (sd_maps_congr s (sd_left h s nh (sd_state u i)) v (sd_state v j) j)

theorem sd_distrib (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W) :
    sd_eq (sd_mul Q e f o (mc_sum Q e f U V) W) (mc_sum Q e f (sd_mul Q e f o U W) (sd_mul Q e f o V W)) :=
  sd_symm ((sd_right h s nh w).2 u v (mc_sum_state s u v) sd_refl)

theorem sd_unit (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) : sd_eq (sd_mul Q e f o U (mc_point Q e f e)) U := by
  apply sd_unique h s nh (sd_right h s nh (pm_unit_pos s).1) sd_maps_id _ u
  intro A a
  exact sd_trans (sd_positive h s nh a (pm_unit_pos s)) (fun _ => pm_one h s a)

#print axioms sd_right
#print axioms sd_product
#print axioms sd_restrict
#print axioms sd_positive
#print axioms sd_left
#print axioms sd_comm
#print axioms sd_congr
#print axioms sd_distrib
#print axioms sd_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
