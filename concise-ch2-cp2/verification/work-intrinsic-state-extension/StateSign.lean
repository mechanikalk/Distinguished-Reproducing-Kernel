import StateInput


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
local notation "V" => (Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "eqc" => polar_code_eq
local notation "neg" => polar_code_neg

/-- The opposite reading cannot have the same sign at a nonzero scalar. -/
theorem st_exclusive (p : Spine (Links K) e f o) {a b : Rc} (live : ¬ eqc a (Z p)) :
    eqc a b → ¬ eqc a (neg p b) := by
  have R := polar_code_equivalence (Links K) e
  intro eq other
  exact live (joint_no_double p (R.trans other (polar_code_opposite p (R.symm eq))))

/-- One explicit pair of arguments separates all four sign tests.
    For each nonzero direction, even a single wrong sign fails. -/
theorem st_sign (r : ReturnsAt K e f o) (c : Bool) (v : V)
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    let D := joint_generator p c v
    let b := (E,Z p,Z p)
    let x := D b
    (∀ u w, joint_read p c u (D u) w (D w)) ∧
    (eqc (P (D x) b) (P x x) ↔ c=false) ∧
    (eqc (P (D x) b) (neg p (P x x)) ↔ c=true) ∧
    (eqc (N (D x) b) (N x x) ↔ c=true) ∧
    (eqc (N (D x) b) (neg p (N x x)) ↔ c=false) := by
  intro p P N D b x
  have R := polar_code_equivalence (Links K) e
  have nz := joint_nonzero r live
  have u := ordered_h_congr p (joint_at_base r c v).2 ((ordered_pair (Links K) e).refl v)
  have top : ¬ eqc (D x).1 (Z p) := by
    unfold x D
    cases c
    · exact fun h => nz (R.trans (R.symm u) h)
    intro h
    have bad := R.trans (R.symm (polar_code_opposite p u)) h
    exact nz (R.trans (R.symm (polar_code_neg_neg r _))
      (R.trans (polar_code_opposite p bad) (joint_zeros p).2.1))
  have pos : ¬ eqc (P (D x) b) (Z p) := fun z =>
    top (R.trans (R.symm (joint_axes r (D x)).1) z)
  have hyp : ¬ eqc (N (D x) b) (Z p) := fun z =>
    pos (R.trans (R.symm (joint_time r (D x)).1) z)
  have hp := st_exclusive p (b:=P x x) pos
  have hn := st_exclusive p (b:=N x x) hyp
  refine ⟨joint_realize r c v,?_⟩
  obtain ⟨a,d⟩ := joint_realize r c v x b
  cases c
  · exact ⟨⟨fun _ => rfl,fun _ => a⟩,⟨fun h => (hp a h).elim,fun h => nomatch h⟩,
      ⟨fun h => (hn h d).elim,fun h => nomatch h⟩,⟨fun _ => rfl,fun _ => d⟩⟩
  exact ⟨⟨fun h => (hp h a).elim,fun h => nomatch h⟩,⟨fun _ => rfl,fun _ => a⟩,
    ⟨fun _ => rfl,fun _ => d⟩,⟨fun h => (hn d h).elim,fun h => nomatch h⟩⟩

#print axioms st_exclusive
#print axioms st_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
