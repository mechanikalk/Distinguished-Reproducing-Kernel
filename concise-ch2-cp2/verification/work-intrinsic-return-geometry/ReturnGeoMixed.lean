import ReturnRigidEntry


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

local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq
local notation "Vec" => (Rc × Rc)
local notation "Vec3" => (Rc × Rc × Rc)
local notation "Zc" => polar_code_zero
local notation "Ec" => polar_code_one (Links K) e
local notation "ng" => polar_code_neg

/-- On either form the adjoint of a mixed product is minus the
    product in the opposite order, even before phase selection. -/
theorem ge_reverse (r : ReturnsAt K e f o) (u v : Vec) (x y : Vec3) :
    let p := r.spine
    let C := ordered_compact p u
    let B := ordered_boost p v
    let P := joint_positive p
    let H := joint_negative p
    eqc (P (C (B x)) y) (ng p (P x (B (C y)))) ∧
    eqc (H (C (B x)) y) (ng p (H x (B (C y)))) := by
  intro p C B P H
  have R := polar_code_equivalence (Links K) e
  have c := joint_realize r true u (B x) y
  have b := joint_realize r false v x (C y)
  exact ⟨R.trans c.1 (polar_code_opposite p b.1), R.trans c.2 b.2⟩

theorem ge_skew_product (r : ReturnsAt K e f o) {u v : Vec}
    (comm : ∀ x, ordered_eq3 (ordered_compact r.spine u (ordered_boost r.spine v x))
      (ordered_boost r.spine v (ordered_compact r.spine u x))) (x y : Vec3) :
    let p := r.spine
    let A := fun z => ordered_compact p u (ordered_boost p v z)
    let P := joint_positive p
    let H := joint_negative p
    eqc (P (A x) y) (ng p (P x (A y))) ∧ eqc (H (A x) y) (ng p (H x (A y))) := by
  intro p A P H
  have R := polar_code_equivalence (Links K) e
  have T := ordered_triple (Links K) e
  have b := joint_congr p (T.refl x) (T.symm (comm y))
  have a := ge_reverse r u v x y
  exact ⟨R.trans a.1 (polar_code_opposite p b.1),R.trans a.2 (polar_code_opposite p b.2)⟩

/-- Two spatial readings of the skew law at one input. -/
def ge_samples (p : Spine Q e f o) (u : polar_code_carrier Q e × polar_code_carrier Q e) :=
  let E := polar_code_one Q e
  let Z := Zc p
  let U := (E,Z)
  let z := (Z,U)
  let A := fun x => ordered_compact p u (ordered_boost p U x)
  let P := joint_positive p
  let test := fun y => eqc (P (A z) y) (ng p (P z (A y)))
  test z ∧ test (Z,Z,E)

theorem ge_probe_motion (r : ReturnsAt K e f o) {u : Vec} (test : ge_samples r.spine u) :
    let p := r.spine
    let U := (Ec,Zc p)
    let z := (Zc p,U)
    let B := ordered_boost p U
    let C := ordered_compact p u
    ordered_eq2 (C (B z)).2 (B (C z)).2 := by
  intro p U z B C
  have R := polar_code_equivalence (Links K) e
  have l := joint_axes r (C (B z))
  have h := joint_axes r (B (C z))
  have flip (y : Vec3) (t : eqc (joint_positive p (C (B z)) y)
      (ng p (joint_positive p z (C (B y))))) :
      eqc (joint_positive p (C (B z)) y) (joint_positive p (B (C z)) y) := by
    have b := joint_realize r false U (C z) y
    have c := joint_realize r true u z (B y)
    exact R.trans t (R.symm (R.trans b.1 c.1))
  exact ⟨R.trans (R.symm l.2.1) (R.trans (flip _ test.1) h.2.1),
    R.trans (R.symm l.2.2) (R.trans (flip _ test.2) h.2.2)⟩

#print axioms ge_reverse
#print axioms ge_skew_product
#print axioms ge_samples
#print axioms ge_probe_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
