import ReturnGeoMixed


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

/-- No square or normalization is required for skewness. -/
theorem ge_direction (r : ReturnsAt K e f o) {u : Vec} (test : ge_samples r.spine u) :
    let p := r.spine
    eqc (polar_code_star p u.1) (ng p u.1) ∧ eqc u.2 (Zc p) := by
  intro p
  let U := (Ec,Zc p)
  let a := ng p (ordered_h p U u)
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  obtain ⟨_,_,_,_,_,_,mul1,_⟩ := polar_code_laws r
  obtain ⟨unit,first⟩ := ordered_mark r
  have scaled : ordered_eq2 u (ordered_scale p a U) :=
    P.trans (P.symm (ordered_one r unit u)) (ge_probe_motion r test)
  have val : eqc u.1 a := R.trans scaled.1 (mul1 a)
  have flipped := R.trans val (polar_code_opposite p (first u))
  exact ⟨R.trans (R.symm (polar_code_neg_neg r (polar_code_star p u.1)))
    (R.symm (polar_code_opposite p flipped)),R.trans scaled.2 (joint_mul_zero p a).1⟩

theorem ge_scalar_commutes (r : ReturnsAt K e f o) {u v : Vec} {a : Rc}
    (sk : eqc (polar_code_star r.spine a) (ng r.spine a))
    (sc : ordered_eq2 u (ordered_scale r.spine a v)) (x : Vec3) :
    let p := r.spine
    let C := ordered_compact p u
    let B := ordered_boost p v
    ordered_eq3 (C (B x)) (B (C x)) := by
  intro p C B
  have T := ordered_triple (Links K) e
  have rot := ordered_rotate r sk sc
  exact T.trans (rot (B x))
    (T.symm (T.trans (ordered_B_congr p v (rot x)) (ordered_commute r a v _)))

theorem ge_both (r : ReturnsAt K e f o) {u : Vec}
    (sk : eqc (polar_code_star r.spine u.1) (ng r.spine u.1))
    (off : eqc u.2 (Zc r.spine)) (x y : Vec3) :
    let p := r.spine
    let A := fun z => ordered_compact p u (ordered_boost p (Ec,Zc p) z)
    let P := joint_positive p
    let H := joint_negative p
    eqc (P (A x) y) (ng p (P x (A y))) ∧ eqc (H (A x) y) (ng p (H x (A y))) := by
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,_,_,_,_,mul1,_⟩ := polar_code_laws r
  have sc : ordered_eq2 u (ordered_scale r.spine u.1 (Ec,Zc r.spine)) :=
    ⟨R.symm (mul1 u.1),R.trans off (R.symm (joint_mul_zero r.spine u.1).1)⟩
  exact ge_skew_product r (ge_scalar_commutes r sk sc) x y

theorem ge_samples_iff (r : ReturnsAt K e f o) (u : Vec) :
    ge_samples r.spine u ↔
      eqc (polar_code_star r.spine u.1) (ng r.spine u.1) ∧ eqc u.2 (Zc r.spine) := by
  refine ⟨ge_direction r,?_⟩
  rintro ⟨sk,off⟩
  let z := (Zc r.spine,Ec,Zc r.spine)
  exact ⟨(ge_both r sk off z z).1,(ge_both r sk off z (Zc r.spine,Zc r.spine,Ec)).1⟩

#print axioms ge_direction
#print axioms ge_scalar_commutes
#print axioms ge_both
#print axioms ge_samples_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
