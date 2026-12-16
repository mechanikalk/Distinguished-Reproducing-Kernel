import ReturnSignedProduct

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

theorem sd_assoc (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W) :
    sd_eq (sd_mul Q e f o (sd_mul Q e f o U V) W) (sd_mul Q e f o U (sd_mul Q e f o V W)) := by
  apply sd_unique h s nh (sd_maps_comp (sd_right h s nh v) (sd_right h s nh w))
    (sd_right h s nh (sd_product h s nh v w)) _ u
  intro A a
  apply sd_unique h s nh (sd_maps_comp (sd_left h s nh a.1) (sd_right h s nh w))
    (sd_maps_comp (sd_right h s nh w) (sd_left h s nh a.1)) _ v
  intro B b
  apply sd_unique h s nh (sd_left h s nh (sd_product h s nh a.1 b.1))
    (sd_maps_comp (sd_left h s nh b.1) (sd_left h s nh a.1)) _ w
  intro C c
  have l := sd_trans (sd_congr h s nh (sd_product h s nh a.1 b.1) c.1
    (sd_positive h s nh a b) sd_refl) (sd_positive h s nh (pm_pos s a b) c)
  have r := sd_trans (sd_congr h s nh a.1 (sd_product h s nh b.1 c.1)
    sd_refl (sd_positive h s nh b c)) (sd_positive h s nh a (pm_pos s b c))
  exact sd_trans l (sd_trans (fun _ => pm_assoc s a b c) (sd_symm r))

theorem sd_zero_map (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_state Q e f) G) : sd_eq (G (mc_point Q e f o)) (mc_point Q e f o) := by
  have z := (pm_zero_pos s).1
  have b := g.1 z
  exact sd_add_cancel h s nh b z b
    (sd_trans (g.2 z z z (fun _ => mc_sum_zero s z)) (fun _ => (mc_sum_zero_left s b).symm))

theorem sd_neg_map (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_state Q e f) G) (u : mc_state Q e f U) :
    sd_eq (G (mc_neg Q e f o U)) (mc_neg Q e f o (G U)) := by
  have a := g.1 u
  have b := mc_neg_state s u
  have m := g.2 u b (pm_zero_pos s).1 (fun _ => sd_inv h s nh u)
  exact sd_cancel h s nh a (g.1 b) (mc_neg_state s a)
    (sd_trans (sd_trans m (sd_zero_map h s nh g)) (fun _ => (sd_inv h s nh a).symm))

theorem sd_neg_congr (eq : sd_eq U V) : sd_eq (mc_neg Q e f o U) (mc_neg Q e f o V) := by
  intro x
  constructor
  · rintro ⟨a,t,p⟩
    exact ⟨a,⟨t.1,fun y vy => t.2 y ((eq y).mpr vy)⟩,p⟩
  rintro ⟨a,t,p⟩
  exact ⟨a,⟨t.1,fun y uy => t.2 y ((eq y).mp uy)⟩,p⟩

theorem sd_neg_pair (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) :
    sd_eq (sd_mul Q e f o (mc_neg Q e f o U) (mc_neg Q e f o V)) (sd_mul Q e f o U V) :=
  sd_trans (sd_neg_map (G:=fun A => sd_mul Q e f o A (mc_neg Q e f o V)) h s nh (sd_right h s nh (mc_neg_state s v)) u)
    (sd_trans (sd_neg_congr (Q:=Q) (e:=e) (f:=f) (o:=o) (sd_neg_map (G:=sd_mul Q e f o U) h s nh (sd_left h s nh u) v))
      (fun _ => mc_neg_neg s (sd_product h s nh u v)))

#print axioms sd_assoc
#print axioms sd_zero_map
#print axioms sd_neg_map
#print axioms sd_neg_congr
#print axioms sd_neg_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
