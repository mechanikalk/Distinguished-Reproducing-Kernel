import ReturnComplexAssoc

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

theorem cs_add_congr (a : cs_eq α γ) (b : cs_eq β δ) :
    cs_eq (cs_add Q e f α β) (cs_add Q e f γ δ) :=
  ⟨sd_add a.1 b.1,sd_add a.2 b.2⟩

theorem cs_neg_congr (a : cs_eq α β) : cs_eq (cs_neg Q e f o α) (cs_neg Q e f o β) :=
  ⟨sd_neg_congr a.1,sd_neg_congr a.2⟩

theorem cs_star_congr (a : cs_eq α β) : cs_eq (cs_conj Q e f o α) (cs_conj Q e f o β) :=
  ⟨a.1,sd_neg_congr a.2⟩

theorem cs_mul_congr (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (a : cs_eq α γ) (b : cs_eq β δ) :
    cs_eq (cs_mul Q e f o α β) (cs_mul Q e f o γ δ) :=
  ⟨sd_add (sd_congr h s nh u.1 v.1 a.1 b.1)
    (sd_neg_congr (sd_congr h s nh u.2 v.2 a.2 b.2)),
    sd_add (sd_congr h s nh u.1 v.2 a.1 b.2) (sd_congr h s nh u.2 v.1 a.2 b.1)⟩

theorem cs_add_assoc (s : Start Q e f o) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) :
    cs_eq (cs_add Q e f (cs_add Q e f α β) γ) (cs_add Q e f α (cs_add Q e f β γ)) :=
  ⟨fun _ => mc_sum_assoc s u.1 v.1 w.1,fun _ => mc_sum_assoc s u.2 v.2 w.2⟩

theorem cs_add_comm (s : Start Q e f o) : cs_eq (cs_add Q e f α β) (cs_add Q e f β α) :=
  ⟨sd_commute s,sd_commute s⟩

theorem cs_add_zero (s : Start Q e f o) (u : cs_state Q e f α) : cs_eq (cs_add Q e f α (cs_zero Q e f o)) α :=
  ⟨fun _ => mc_sum_zero s u.1,fun _ => mc_sum_zero s u.2⟩

theorem cs_add_neg (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : cs_eq (cs_add Q e f α (cs_neg Q e f o α)) (cs_zero Q e f o) :=
  ⟨fun _ => sd_inv h s nh u.1,fun _ => sd_inv h s nh u.2⟩

theorem cs_add_cancel (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ)
    (eq : cs_eq (cs_add Q e f α β) (cs_add Q e f α γ)) : cs_eq β γ :=
  ⟨sd_cancel h s nh u.1 v.1 w.1 eq.1,sd_cancel h s nh u.2 v.2 w.2 eq.2⟩

theorem cs_mul_comm (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) : cs_eq (cs_mul Q e f o α β) (cs_mul Q e f o β α) :=
  ⟨sd_add (sd_comm h s nh u.1 v.1) (sd_neg_congr (sd_comm h s nh u.2 v.2)),
    sd_trans (sd_add (sd_comm h s nh u.1 v.2) (sd_comm h s nh u.2 v.1)) (sd_commute s)⟩

theorem cs_signed_zero (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) : sd_eq (sd_mul Q e f o U (mc_point Q e f o)) (mc_point Q e f o) :=
  sd_zero_map h s nh (sd_left h s nh u)

theorem cs_neg_zero (s : Start Q e f o) : sd_eq (mc_neg Q e f o (mc_point Q e f o)) (mc_point Q e f o) :=
  sd_neg_point s (adjoint_zero s.1.spine)
    ((Seed.moves s.1.spine.incidence s.1.spine.moves).plus_zero (adjoint_zero s.1.spine).1 s.1.spine.origin)

theorem cs_scale (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : mc_state Q e f U) :
    cs_eq (cs_mul Q e f o α (cs_real Q e f o U)) (sd_mul Q e f o α.1 U,sd_mul Q e f o α.2 U) :=
  ⟨sd_trans (sd_add sd_refl (sd_trans (sd_neg_congr (cs_signed_zero h s nh u.2))
      (cs_neg_zero s))) (fun _ => mc_sum_zero s (sd_product h s nh u.1 v)),
   sd_trans (sd_add (cs_signed_zero h s nh u.1) sd_refl)
      (fun _ => mc_sum_zero_left s (sd_product h s nh u.2 v))⟩

theorem cs_unit (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : cs_eq (cs_mul Q e f o α (cs_one Q e f o)) α :=
  cs_trans (cs_scale h s nh u (pm_unit_pos s).1) ⟨sd_unit h s nh u.1,sd_unit h s nh u.2⟩

theorem cs_absorb (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : cs_eq (cs_mul Q e f o α (cs_zero Q e f o)) (cs_zero Q e f o) :=
  cs_trans (cs_scale h s nh u (pm_zero_pos s).1)
    ⟨cs_signed_zero h s nh u.1,cs_signed_zero h s nh u.2⟩

theorem cs_not_zero (s : Start Q e f o) : ¬ cs_eq (cs_one Q e f o) (cs_zero Q e f o) :=
  fun eq => lub_absurd s (lub_unit_positive s)
    ((eq.1 e).mp (norm_refl s.1.spine (adjoint_unit s.1.spine).1))

#print axioms cs_add_congr
#print axioms cs_neg_congr
#print axioms cs_star_congr
#print axioms cs_mul_congr
#print axioms cs_add_assoc
#print axioms cs_add_comm
#print axioms cs_add_zero
#print axioms cs_add_neg
#print axioms cs_add_cancel
#print axioms cs_mul_comm
#print axioms cs_signed_zero
#print axioms cs_neg_zero
#print axioms cs_scale
#print axioms cs_unit
#print axioms cs_absorb
#print axioms cs_not_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
