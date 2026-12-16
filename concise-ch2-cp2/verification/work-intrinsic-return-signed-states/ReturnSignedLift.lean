import ReturnSignedSplit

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

/-- A map preserves defined sums including their comparison labels. -/
def sd_map (Q : X → X → Prop) (e f : X) (D : (X → Prop) → Prop)
    (G : (X → Prop) → X → Prop) :=
  (∀ {U}, D U → mc_state Q e f (G U)) ∧
    ∀ {U V W}, D U → D V → D W → sd_eq (mc_sum Q e f U V) W → sd_eq (mc_sum Q e f (G U) (G V)) (G W)

/-- Evaluate an additive map by its graph on all differences of positive states.
    This definition does not choose a sign or a decomposition. -/
def sd_extend (Q : X → X → Prop) (e f o : X) (G : (X → Prop) → X → Prop)
    (U : X → Prop) (x : X) :=
  ∃ A B, sd_rep Q e f o U A B ∧ mc_sum Q e f (G A) (mc_neg Q e f o (G B)) x

theorem sd_remove (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) :
    sd_eq (mc_sum Q e f (mc_sum Q e f U (mc_neg Q e f o V)) V) U :=
  fun x => (mc_sum_assoc s u (mc_neg_state s v) v).trans
    ((sd_add (sd_refl (U:=U)) (sd_trans (sd_commute s) (fun _ => sd_inv h s nh v)) x).trans
      (mc_sum_zero s u))

theorem sd_add_cancel (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W)
    (eq : sd_eq (mc_sum Q e f U W) (mc_sum Q e f V W)) : sd_eq U V :=
  sd_cancel h s nh w u v (sd_trans (sd_commute s) (sd_trans eq (sd_commute s)))

theorem sd_balance (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W) (z : mc_state Q e f Z)
    (uw : sd_eq (mc_sum Q e f U W) P) (vz : sd_eq (mc_sum Q e f V Z) J)
    (cross : sd_eq (mc_sum Q e f P Z) (mc_sum Q e f J W)) : sd_eq U V := by
  apply sd_add_cancel h s nh u v w
  apply sd_add_cancel h s nh (mc_sum_state s u w) (mc_sum_state s v w) z
  have a : sd_eq (mc_sum Q e f (mc_sum Q e f U W) Z) (mc_sum Q e f P Z) := sd_add uw sd_refl
  have b : sd_eq (mc_sum Q e f (mc_sum Q e f V Z) W) (mc_sum Q e f J W) := sd_add vz sd_refl
  exact sd_trans a (sd_trans cross (sd_trans (sd_symm b) (sd_exchange s v z w)))

theorem sd_independent (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_pos Q e f o) G) (u : mc_state Q e f U)
    (a : sd_rep Q e f o U A₁ B₁) (b : sd_rep Q e f o U A₂ B₂) :
    sd_eq (mc_sum Q e f (G A₁) (mc_neg Q e f o (G B₁))) (mc_sum Q e f (G A₂) (mc_neg Q e f o (G B₂))) := by
  have left := g.1 a.1
  have right := g.1 b.1
  have i := g.1 a.2.1
  have j := g.1 b.2.1
  have top : sd_eq (mc_sum Q e f A₁ B₂) (mc_sum Q e f A₂ B₁) :=
    sd_trans (sd_add (sd_symm a.2.2) sd_refl)
      (sd_trans (sd_exchange s u a.2.1.1 b.2.1.1) (sd_add b.2.2 sd_refl))
  have r := pm_sum_pos s b.1 a.2.1
  exact sd_balance h s nh (mc_sum_state s left (mc_neg_state s i))
    (mc_sum_state s right (mc_neg_state s j)) i j
    (sd_remove h s nh left i) (sd_remove h s nh right j)
    (sd_trans (g.2 a.1 b.2.1 r top) (sd_symm (g.2 b.1 a.2.1 r sd_refl)))

#print axioms sd_map
#print axioms sd_extend
#print axioms sd_remove
#print axioms sd_add_cancel
#print axioms sd_balance
#print axioms sd_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
