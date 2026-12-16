import ReturnComplexArithmetic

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
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

theorem cs_star_star (s : Start Q e f o) (u : cs_state Q e f α) : cs_eq (cs_conj Q e f o (cs_conj Q e f o α)) α :=
  ⟨sd_refl,fun _ => mc_neg_neg s u.2⟩

theorem cs_star_add (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) : cs_eq (cs_conj Q e f o (cs_add Q e f α β)) (cs_add Q e f (cs_conj Q e f o α) (cs_conj Q e f o β)) :=
  ⟨sd_refl,cs_neg_sum h s nh u.2 v.2⟩

theorem cs_star_mul (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) : cs_eq (cs_conj Q e f o (cs_mul Q e f o α β)) (cs_mul Q e f o (cs_conj Q e f o α) (cs_conj Q e f o β)) := by
  have a := sd_neg_map (G:=sd_mul Q e f o α.1) h s nh (sd_left h s nh u.1) v.2
  have b := sd_neg_map (G:=fun A => sd_mul Q e f o A β.1) h s nh (sd_right h s nh v.1) u.2
  exact ⟨sd_add sd_refl (sd_neg_congr (sd_symm (sd_neg_pair h s nh u.2 v.2))),
    sd_trans (cs_neg_sum h s nh (sd_product h s nh u.1 v.2) (sd_product h s nh u.2 v.1))
      (sd_symm (sd_add a b))⟩

theorem cs_star_one (s : Start Q e f o) : cs_eq (cs_conj Q e f o (cs_one Q e f o)) (cs_one Q e f o) :=
  ⟨sd_refl,cs_neg_zero s⟩

theorem cs_norm_pos (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : mc_pos Q e f o (cs_norm Q e f o α) :=
  pm_sum_pos s (sd_square h s nh u.1) (sd_square h s nh u.2)

theorem cs_norm_congr (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (a : cs_eq α β) : sd_eq (cs_norm Q e f o α) (cs_norm Q e f o β) :=
  sd_add (sd_congr h s nh u.1 u.1 a.1 a.1) (sd_congr h s nh u.2 u.2 a.2 a.2)

/-- Multiplication by the adjoint recovers the sum of the two squares. -/
theorem cs_factor (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : cs_eq (cs_mul Q e f o α (cs_conj Q e f o α)) (cs_real Q e f o (cs_norm Q e f o α)) := by
  have a := sd_neg_map (G:=sd_mul Q e f o α.2) h s nh (sd_left h s nh u.2) u.2
  have b := sd_neg_map (G:=sd_mul Q e f o α.1) h s nh (sd_left h s nh u.1) u.2
  have ix := sd_product h s nh u.1 u.2
  exact ⟨sd_add sd_refl (sd_trans (sd_neg_congr a)
      (fun _ => mc_neg_neg s (sd_product h s nh u.2 u.2))),
    sd_trans (sd_add b (sd_comm h s nh u.2 u.1))
      (sd_trans (sd_commute s) (fun _ => sd_inv h s nh ix))⟩

theorem cs_real_mul (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) :
    cs_eq (cs_mul Q e f o (cs_real Q e f o U) (cs_real Q e f o V)) (cs_real Q e f o (sd_mul Q e f o U V)) :=
  cs_trans (cs_scale h s nh (cs_real_state s u) v)
    ⟨sd_refl,sd_zero_map h s nh (sd_right h s nh v)⟩

theorem cs_norm_one (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) : sd_eq (cs_norm Q e f o (cs_one Q e f o)) (mc_point Q e f e) :=
  (cs_trans (cs_symm (cs_factor h s nh (cs_one_state s)))
    (cs_trans (cs_mul_congr h s nh (cs_one_state s) (cs_conj_state s (cs_one_state s))
      cs_refl (cs_star_one s)) (cs_unit h s nh (cs_one_state s)))).1

#print axioms cs_star_star
#print axioms cs_star_add
#print axioms cs_star_mul
#print axioms cs_star_one
#print axioms cs_norm_pos
#print axioms cs_norm_congr
#print axioms cs_factor
#print axioms cs_real_mul
#print axioms cs_norm_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
