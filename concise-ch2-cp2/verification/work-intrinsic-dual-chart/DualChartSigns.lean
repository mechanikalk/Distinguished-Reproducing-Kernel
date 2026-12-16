import RadialGrowthEntry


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

local notation "Rc" => polar_code_carrier (Links K) e
local notation "V" => (Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "eqc" => polar_code_eq
local notation "neg" => polar_code_neg

/-- The two generators have opposite nonzero first coordinates on (0,v). -/
theorem dc_distinct (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    ¬ ordered_eq3 (ordered_boost p v (Z p,v)) (ordered_compact p v (Z p,v)) :=
  fun same => joint_nonzero r live (joint_no_double r.spine same.1)

/-- A single pair determines the global adjoint law for any generator and form.
True denotes the compact generator, the positive form and the skew law respectively. -/
theorem dc_sign_from_pair (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) (s t skew : Bool) :
    let p := r.spine
    let G := joint_generator p s v
    let H := cond t (joint_positive p) (joint_negative p)
    let check := fun x y => eqc (H (G x) y) (cond skew (neg p (H x (G y))) (H x (G y)))
    check (Z p,v) (E,Z p,Z p) ↔ ∀ x y, check x y := by
  intro p G H check
  constructor
  · intro h
    have law := (sd_sign_iff r live s t (cond s t (!t))).mpr rfl
    exact (sd_sign_iff r live s t skew).mpr
      (sd_sign_pin p (sd_sign_live r live s t) h (law _ _))
  exact fun h => h _ _

/-- The pair (0,v) and (1,0,0) simultaneously rejects the wrong sign in all
four tests. Each generator is skew on its own form and self-adjoint on the other. -/
theorem dc_signs (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let B := ordered_boost p v
    let C := ordered_compact p v
    let P := joint_positive p
    let N := joint_negative p
    let x := (Z p,v)
    let y := (E,Z p,Z p)
    (¬ ordered_eq3 (B x) (C x)) ∧
    (¬ eqc (P (B x) y) (neg p (P x (B y)))) ∧
    (¬ eqc (N (B x) y) (N x (B y))) ∧
    (¬ eqc (P (C x) y) (P x (C y))) ∧
    (¬ eqc (N (C x) y) (neg p (N x (C y)))) := by
  intro p B C P N x y
  have test (s t skew : Bool) :=
    (dc_sign_from_pair r live s t skew).trans (sd_sign_iff r live s t skew)
  exact ⟨dc_distinct r live,
    fun h => Bool.noConfusion ((test false true true).mp h),
    fun h => Bool.noConfusion ((test false false false).mp h),
    fun h => Bool.noConfusion ((test true true false).mp h),
    fun h => Bool.noConfusion ((test true false true).mp h)⟩

#print axioms dc_distinct
#print axioms dc_sign_from_pair
#print axioms dc_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
