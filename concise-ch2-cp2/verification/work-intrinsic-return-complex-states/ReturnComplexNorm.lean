import ReturnComplexConj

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

theorem cs_shuffle (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    cs_eq (cs_mul Q e f o (cs_mul Q e f o α β) (cs_mul Q e f o γ δ)) (cs_mul Q e f o (cs_mul Q e f o α γ) (cs_mul Q e f o β δ)) := by
  have vu := cs_mul_state h s nh v w
  have vw := cs_mul_state h s nh w j
  have mid := cs_trans (cs_symm (cs_assoc h s nh v w j))
    (cs_trans (cs_mul_congr h s nh vu j (cs_mul_comm h s nh v w) cs_refl)
      (cs_assoc h s nh w v j))
  exact cs_trans (cs_assoc h s nh u v vw)
    (cs_trans (cs_mul_congr h s nh u (cs_mul_state h s nh v vw) cs_refl mid)
      (cs_symm (cs_assoc h s nh u w (cs_mul_state h s nh v j))))

/-- The positive norm of a product is the product of the norms. -/
theorem cs_norm_mul (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) :
    sd_eq (cs_norm Q e f o (cs_mul Q e f o α β)) (pm_mul Q e f o (cs_norm Q e f o α) (cs_norm Q e f o β)) := by
  have t := cs_mul_state h s nh u v
  have au := cs_conj_state s u
  have bv := cs_conj_state s v
  have x := cs_norm_pos h s nh u
  have y := cs_norm_pos h s nh v
  have a := cs_trans (cs_symm (cs_factor h s nh t))
    (cs_mul_congr h s nh t (cs_conj_state s t) cs_refl (cs_star_mul h s nh u v))
  have b := cs_trans (cs_shuffle h s nh u v au bv)
    (cs_mul_congr h s nh (cs_mul_state h s nh u au) (cs_mul_state h s nh v bv)
      (cs_factor h s nh u) (cs_factor h s nh v))
  exact sd_trans (cs_trans (cs_trans a b) (cs_real_mul h s nh x.1 y.1)).1
    (sd_positive h s nh x y)

theorem cs_sum_zero (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) :
    sd_eq (mc_sum Q e f U V) (mc_point Q e f o) ↔ sd_eq U (mc_point Q e f o) ∧ sd_eq V (mc_point Q e f o) := by
  constructor
  · intro sum
    exact ⟨fun x => ⟨fun t => (sum x).mp (pm_sum_above s u v x t),mc_down s u.1 u.2⟩,
      fun x => ⟨fun t => (sum x).mp ((mc_sum_comm s).mpr (pm_sum_above s v u x t)),
        mc_down s v.1 v.2⟩⟩
  rintro ⟨a,b⟩
  exact sd_trans (sd_add a b) (fun _ => mc_sum_zero s (pm_zero_pos s).1)

/-- Anisotropy for the completed scalar, with no assumption that comparison
    states have been represented by original points. -/
theorem cs_anisotropic (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) :
    sd_eq (cs_norm Q e f o α) (mc_point Q e f o) ↔ cs_eq α (cs_zero Q e f o) :=
  (cs_sum_zero s (sd_square h s nh u.1) (sd_square h s nh u.2)).trans
    (and_congr (sd_reduced h s nh u.1) (sd_reduced h s nh u.2))

theorem cs_unit_left (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : cs_eq (cs_mul Q e f o (cs_one Q e f o) α) α :=
  cs_trans (cs_mul_comm h s nh (cs_one_state s) u) (cs_unit h s nh u)

theorem cs_undo (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) (inv : cs_eq (cs_mul Q e f o α β) (cs_one Q e f o)) :
    cs_eq (cs_mul Q e f o α (cs_mul Q e f o β γ)) γ :=
  cs_trans (cs_symm (cs_assoc h s nh u v w))
    (cs_trans (cs_mul_congr h s nh (cs_mul_state h s nh u v) w inv cs_refl)
      (cs_unit_left h s nh w))

#print axioms cs_shuffle
#print axioms cs_norm_mul
#print axioms cs_sum_zero
#print axioms cs_anisotropic
#print axioms cs_unit_left
#print axioms cs_undo
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
