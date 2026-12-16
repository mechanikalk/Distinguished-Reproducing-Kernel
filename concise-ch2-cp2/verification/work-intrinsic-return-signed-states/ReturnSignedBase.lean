import ReturnBallRecord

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

/-- Equality throughout the construction is agreement on comparisons. -/
def sd_eq (U V : X → Prop) := ∀ x, U x ↔ V x

theorem sd_refl : sd_eq U U := fun _ => Iff.rfl

theorem sd_symm (uv : sd_eq U V) : sd_eq V U := fun x => (uv x).symm

theorem sd_trans (uv : sd_eq U V) (vw : sd_eq V W) : sd_eq U W :=
  fun x => (uv x).trans (vw x)

theorem sd_state (u : mc_state Q e f U) (uv : sd_eq U V) : mc_state Q e f V := by
  obtain ⟨x,ux⟩ := u.1
  obtain ⟨b,ub⟩ := u.2.1
  refine ⟨⟨x,(uv x).mp ux⟩,⟨b,ub.1,fun t vt => ub.2 t ((uv t).mpr vt)⟩,?_⟩
  intro y
  refine ⟨fun vy => mc_in (mc_fixed u ((uv y).mpr vy)) vy,?_⟩
  intro hy
  exact (uv y).mp ((u.2.2 y).mpr ⟨hy.1,fun a ua =>
    hy.2 a ⟨ua.1,fun t vt => ua.2 t ((uv t).mpr vt)⟩⟩)

theorem sd_add (i : sd_eq U W) (j : sd_eq V Z) :
    sd_eq (mc_sum Q e f U V) (mc_sum Q e f W Z) := pm_sum_congr i j

theorem sd_commute (s : Start Q e f o) :
    sd_eq (mc_sum Q e f U V) (mc_sum Q e f V U) := fun _ => mc_sum_comm s

theorem sd_exchange (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (w : mc_state Q e f W) :
    sd_eq (mc_sum Q e f (mc_sum Q e f U V) W) (mc_sum Q e f (mc_sum Q e f U W) V) :=
  fun _ => (mc_sum_assoc s u v w).trans
    ((sd_add sd_refl (sd_commute s) _).trans (mc_sum_assoc s u w v).symm)

theorem sd_shuffle (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (w : mc_state Q e f W) (z : mc_state Q e f Z) :
    sd_eq (mc_sum Q e f (mc_sum Q e f U V) (mc_sum Q e f W Z))
      (mc_sum Q e f (mc_sum Q e f U W) (mc_sum Q e f V Z)) :=
  fun _ => (mc_sum_assoc s (mc_sum_state s u v) w z).symm.trans
    ((sd_add (sd_exchange s u v w) sd_refl _).trans (mc_sum_assoc s (mc_sum_state s u w) v z))

#print axioms sd_eq
#print axioms sd_refl
#print axioms sd_symm
#print axioms sd_trans
#print axioms sd_state
#print axioms sd_add
#print axioms sd_commute
#print axioms sd_exchange
#print axioms sd_shuffle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
