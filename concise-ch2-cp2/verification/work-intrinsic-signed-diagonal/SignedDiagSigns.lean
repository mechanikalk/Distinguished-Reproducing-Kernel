import SignedDiagNative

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq
local notation "V" => (Rc × Rc)
local notation "W" => (Rc × Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "neg" => polar_code_neg

variable {s : Bool}

theorem sd_sign_pin (p : Spine (Links K) e f o) {a b : Rc} {i j : Bool}
    (live : ¬ eqc a (Z p))
    (hi : eqc a (cond i (neg p b) b)) (hj : eqc a (cond j (neg p b) b)) : i=j := by
  have R := polar_code_equivalence (Links K) e
  cases i <;> cases j
  · rfl
  · exact (live (joint_no_double p (R.trans hj (polar_code_opposite p (R.symm hi))))).elim
  · exact (live (joint_no_double p (R.trans hi (polar_code_opposite p (R.symm hj))))).elim
  · rfl

/-- A single cross entry separates the two adjoint signs in both forms. -/
theorem sd_sign_live (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) (s t : Bool) :
    let p := r.spine
    let z := Z p
    let G := joint_generator p s v
    let H := cond t (joint_positive p) (joint_negative p)
    ¬ eqc (H (G (z,v)) (E,z,z)) z := by
  intro p z G H zero
  have R := polar_code_equivalence (Links K) e
  let a := G (z,v)
  have he : eqc (joint_positive p a (E,z,z)) z := by
    cases t
    · exact R.trans (R.symm (joint_time r a).1) zero
    · exact zero
  have out := R.trans (R.symm (joint_axes r a).1) he
  apply joint_nonzero r live
  cases s
  · exact out
  · exact R.trans (R.symm (polar_code_neg_neg r _))
      (R.trans (polar_code_opposite p out) (joint_zeros p).2.1)

/-- False denotes the hyperbolic generator or form, true the compact one.
    The third Boolean is true for skew and false for self-adjoint.
    The generator is skew precisely on its own geometry. -/
theorem sd_sign_iff (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) (s t skew : Bool) :
    let p := r.spine
    let G := joint_generator p s v
    let H := cond t (joint_positive p) (joint_negative p)
    (∀ x y, eqc (H (G x) y) (cond skew (neg p (H x (G y))) (H x (G y)))) ↔
      skew = cond s t (!t) := by
  intro p G H
  have law (x y : W) :
      eqc (H (G x) y) (cond (cond s t (!t)) (neg p (H x (G y))) (H x (G y))) := by
    have g := joint_realize r s v x y
    cases s <;> cases t
    · exact g.2
    · exact g.1
    · exact g.2
    · exact g.1
  constructor
  · intro h
    exact sd_sign_pin p (sd_sign_live r live s t) (h _ _) (law _ _)
  rintro rfl
  exact law

/-- Both distinct, nonzero infinitesimal directions exist even before
    imposing the product and cycle test. -/
theorem sd_sign_exists (r : ReturnsAt K e f o) :
    let p := r.spine
    ∃ v : V, (¬ ordered_eq2 v (Z p,Z p)) ∧
      (¬ ordered_eq3 (ordered_boost p v (Z p,v)) (ordered_compact p v (Z p,v))) ∧
      ∀ s t skew : Bool, let G := joint_generator p s v
        let H := cond t (joint_positive p) (joint_negative p)
        (∀ x y, eqc (H (G x) y) (cond skew (neg p (H x (G y))) (H x (G y)))) ↔
          skew = cond s t (!t) := by
  intro p
  let v := (E,Z p)
  have live : ¬ ordered_eq2 v (Z p,Z p) := by
    intro no
    have eq := (polar_code_iff (polar_code_one_read (Links K) e) (polar_code_zero_read p)).mp no.1
    exact p.unit (eq.symm ▸ p.origin)
  exact ⟨v,live,fun same => joint_nonzero r live (joint_no_double p same.1),sd_sign_iff r live⟩

#print axioms sd_sign_pin
#print axioms sd_sign_live
#print axioms sd_sign_iff
#print axioms sd_sign_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
