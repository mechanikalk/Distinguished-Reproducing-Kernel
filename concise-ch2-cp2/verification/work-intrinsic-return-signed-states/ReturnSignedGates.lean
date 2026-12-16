import ReturnSignedBit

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

/-- Equality between known states permits a case analysis on a proposition
    because the resulting equality is stable. -/
theorem sd_cases (h : rf_law Q e o) (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (P : Prop) (yes : P → sd_eq U V) (no : ¬ P → sd_eq U V) : sd_eq U V :=
  sd_stable h s u v (fun bad => bad (no (fun p => bad (yes p))))

theorem sd_neg_point (s : Start Q e f o) (fx : Adjoint Q e f x x) (xy : Plus Q e f x y o) :
    sd_eq (mc_neg Q e f o (mc_point Q e f x)) (mc_point Q e f y) := by
  have fy := cx_negative_fixed s.1.spine fx xy
  intro t
  constructor
  · rintro ⟨a,up,ta⟩
    exact (mc_neg_compare s xy ta).mp (up.2 x (norm_refl s.1.spine fx.1))
  intro ty
  obtain ⟨a,fa,ta⟩ := cx_mirror s.1.spine (mc_left s fy ty)
  have xa := (mc_neg_compare s xy ta).mpr ty
  exact ⟨a,⟨fa,fun _ zx => norm_trans s.1.spine s.from_contact zx xa⟩,ta⟩

theorem sd_principal_inv (s : Start Q e f o) (fx : Adjoint Q e f x x)
    (eq : sd_eq U (mc_point Q e f x)) : sd_eq (mc_sum Q e f U (mc_neg Q e f o U)) (mc_point Q e f o) := by
  obtain ⟨y,fy,xy⟩ := cx_mirror s.1.spine fx
  have en := sd_trans (sd_neg_congr (Q:=Q) (e:=e) (f:=f) (o:=o) eq) (sd_neg_point s fx xy)
  exact sd_trans (sd_add eq en) (fun _ => mc_sum_point s fx fy xy)

theorem sd_bit_inv (h : rf_law Q e o) (s : Start Q e f o) (P : Prop) :
    sd_eq (mc_sum Q e f (sd_bit Q e f o P) (mc_neg Q e f o (sd_bit Q e f o P))) (mc_point Q e f o) := by
  have b := (pm_binary_pos s P).1
  exact sd_cases h s (mc_sum_state s b (mc_neg_state s b)) (pm_zero_pos s).1 P
    (fun p => sd_principal_inv s (adjoint_unit s.1.spine) (sd_bit_one s p))
    (fun n => sd_principal_inv s (adjoint_zero s.1.spine) ((pm_binary_zero s P).mpr n))

theorem sd_not (h : rf_law Q e o) (s : Start Q e f o) (P : Prop) :
    sd_eq (mc_sum Q e f (sd_bit Q e f o P) (sd_bit Q e f o (¬ P))) (mc_point Q e f e) := by
  apply sd_cases h s (mc_sum_state s (pm_binary_pos s P).1 (pm_binary_pos s (¬ P)).1)
    (pm_unit_pos s).1 P
  · intro p
    have z := (pm_binary_zero s (¬ P)).mpr (fun n => n p)
    exact sd_trans (sd_add (sd_bit_one s p) z) (fun _ => mc_sum_zero s (pm_unit_pos s).1)
  intro n
  exact sd_trans (sd_add ((pm_binary_zero s P).mpr n) (sd_bit_one s n))
    (fun _ => mc_sum_zero_left s (pm_unit_pos s).1)

/-- The complement of a bit is determined by its sum with that bit,
    even when general state cancellation is unavailable. -/
theorem sd_not_unique (h : rf_law Q e o) (s : Start Q e f o) (P : Prop) (u : mc_state Q e f U) :
    sd_eq (mc_sum Q e f (sd_bit Q e f o P) U) (mc_point Q e f e) ↔ sd_eq U (sd_bit Q e f o (¬ P)) := by
  refine ⟨?_,fun eq => sd_trans (sd_add sd_refl eq) (sd_not h s P)⟩
  intro sum
  exact sd_cancel_of_inv s (pm_binary_pos s P).1 u (pm_binary_pos s (¬ P)).1
    (sd_bit_inv h s P) (sd_trans sum (sd_symm (sd_not h s P)))

#print axioms sd_cases
#print axioms sd_neg_point
#print axioms sd_principal_inv
#print axioms sd_bit_inv
#print axioms sd_not
#print axioms sd_not_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
