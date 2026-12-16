import ReturnSignedSquare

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

theorem sd_unit_left (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) : sd_eq (sd_mul Q e f o (mc_point Q e f e) U) U :=
  sd_trans (sd_comm h s nh (pm_unit_pos s).1 u) (sd_unit h s nh u)

theorem sd_undo (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W)
    (inv : sd_eq (sd_mul Q e f o U V) (mc_point Q e f e)) : sd_eq (sd_mul Q e f o U (sd_mul Q e f o V W)) W :=
  sd_trans (sd_symm (sd_assoc h s nh u v w))
    (sd_trans (sd_congr h s nh (sd_product h s nh u v) w inv sd_refl) (sd_unit_left h s nh w))

theorem sd_inverse_unique (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W)
    (inv : sd_eq (sd_mul Q e f o U V) (mc_point Q e f e)) (other : sd_eq (sd_mul Q e f o U W) (mc_point Q e f e)) : sd_eq W V := by
  have vu := sd_trans (sd_comm h s nh v u) inv
  exact sd_trans (sd_symm (sd_undo h s nh v u w vu))
    (sd_trans (sd_congr h s nh v (sd_product h s nh u w) sd_refl other) (sd_unit h s nh v))

theorem sd_inverse_pos (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_pos Q e f o U) (v : mc_state Q e f V) (inv : sd_eq (sd_mul Q e f o U V) (mc_point Q e f e)) : mc_pos Q e f o V := by
  have z := sd_square h s nh v
  have eq := sd_trans (sd_symm (sd_undo h s nh u.1 v v inv)) (sd_positive h s nh u z)
  exact ⟨v,(eq o).mpr (pm_pos s u z).2⟩

theorem sd_inverse_square (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (inv : sd_eq (sd_mul Q e f o U V) (mc_point Q e f e)) : sd_eq (pm_mul Q e f o (sd_mul Q e f o U U) (sd_mul Q e f o V V)) (mc_point Q e f e) := by
  have uv := sd_undo h s nh u v v inv
  have vv := sd_product h s nh v v
  have left := sd_congr h s nh u (sd_product h s nh u vv) sd_refl uv
  exact sd_trans (sd_symm (sd_positive h s nh (sd_square h s nh u) (sd_square h s nh v)))
    (sd_trans (sd_assoc h s nh u u vv) (sd_trans left inv))

/-- A positive scalar in the square is the exact evidence for two-sided
    inversion of a signed state. No order test on the state occurs here. -/
theorem sd_inverse (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) :
    pm_live Q e o (sd_mul Q e f o U U) ↔ ∃ V, mc_state Q e f V ∧
      sd_eq (sd_mul Q e f o U V) (mc_point Q e f e) ∧ sd_eq (sd_mul Q e f o V U) (mc_point Q e f e) ∧
      ∀ W, mc_state Q e f W → sd_eq (sd_mul Q e f o U W) (mc_point Q e f e) → sd_eq W V := by
  constructor
  · intro live
    have sq := sd_square h s nh u
    obtain ⟨B,b,_,inv⟩ := sd_live_inverse h s nh sq live
    have v := sd_product h s nh u b.1
    have eq := sd_trans (sd_symm (sd_assoc h s nh u u b.1))
      (sd_trans (sd_positive h s nh sq b) inv)
    exact ⟨_,v,eq,sd_trans (sd_comm h s nh v u) eq,fun _ w => sd_inverse_unique h s nh u v w eq⟩
  rintro ⟨V,v,inv,_⟩
  exact pm_witness s (sd_square h s nh u) (sd_square h s nh v)
    ((sd_inverse_square h s nh u v inv e).mpr (norm_refl s.1.spine (adjoint_unit s.1.spine).1))

theorem sd_no_inverse_zero (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (inv : sd_eq (sd_mul Q e f o U V) (mc_point Q e f e)) :
    ¬ sd_eq U (mc_point Q e f o) := by
  intro eq
  have z := sd_zero_map h s nh (sd_right h s nh v)
  have bad := sd_trans (sd_symm inv) (sd_trans (sd_congr h s nh u v eq sd_refl) z)
  exact lub_absurd s (lub_unit_positive s) ((bad e).mp
    (norm_refl s.1.spine (adjoint_unit s.1.spine).1))

#print axioms sd_unit_left
#print axioms sd_undo
#print axioms sd_inverse_unique
#print axioms sd_inverse_pos
#print axioms sd_inverse_square
#print axioms sd_inverse
#print axioms sd_no_inverse_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
