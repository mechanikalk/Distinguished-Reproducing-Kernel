import SymmetryCoreSymmetry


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

/-- For an existing chart the synchronized recurrence is
    exactly the joint test on its two forms and its response.
    The arrows in this test need no linearity assumption. -/
theorem sc_adjoints (st : Start Q e f o) :
    let A := Dual Q e true
    let p := (sx_dual st).1.spine
    let R := polar_code_carrier (Links A) e
    let V := R × R × R
    sc_cycle Q e o ↔
      (∃ D T : V → V → Prop, (∀ x, ∃ y, D x y) ∧ (∀ x, ∃ y, T x y) ∧
        joint_tests p false D ∧ joint_tests p true T ∧ joint_trace p D T) ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response A e f x (n+n+1) (m+m) w := by
  have r := (sx_dual st).1
  exact (sc_joint st).trans
    (and_congr ((ordered_full r).symm.trans ((ordered_cycle_iff r).symm.trans
      (joint_cycle r))) Iff.rfl)

/-- A single scalar rotation couples the two actions in all
    directions. It acts skew-adjointly for both forms. -/
theorem sc_rotate (st : Start Q e f o) (c : sc_cycle Q e o) :
    let p := (sx_dual st).1.spine
    let P := joint_positive p
    let N := joint_negative p
    ∃ i, ordered_phase p i ∧ ordered_products p (ordered_scale p i) ∧
      (∀ v x, ordered_eq3 (ordered_compact p (ordered_scale p i v) x)
        (ordered_act p i (ordered_boost p v x))) ∧
      (∀ x y, polar_code_eq (P (ordered_act p i x) y) (polar_code_neg p (P x (ordered_act p i y))) ∧
        polar_code_eq (N (ordered_act p i x) y) (polar_code_neg p (N x (ordered_act p i y)))) ∧
      ∀ v x y,
        let B := ordered_boost p v
        let C := ordered_compact p v
        polar_code_eq (P (B x) y) (P x (B y)) ∧
        polar_code_eq (N (B x) y) (polar_code_neg p (N x (B y))) ∧
        polar_code_eq (P (C x) y) (polar_code_neg p (P x (C y))) ∧
        polar_code_eq (N (C x) y) (N x (C y)) := by
  have r := (sx_dual st).1
  obtain ⟨i,ph,prod,_⟩ := sx_operators st ((sc_marked st).mp c)
  refine ⟨i,ph,prod,?_,ordered_skew r ph,?_⟩
  · exact fun v x => ordered_rotate r ph.1 (v:=v) ((ordered_pair _ _).refl _) x
  intro v x y
  obtain ⟨b,d,n,u⟩ := positive_forms_adjoints r v x y
  exact ⟨b,n,d,u⟩

theorem sc_admissible :
    sc_base Q e o ∧ sc_cycle Q e o ↔ ∃ f, br_law Q e f o ∧ rl_round Q e o := by
  apply sc_recover.trans
  constructor
  · rintro ⟨i,st,r⟩
    exact sx_fixed.mp ⟨sx_env_of st,sx_return_of st,r⟩
  intro h
  obtain ⟨g,r,rep⟩ := sx_fixed.mpr h
  obtain ⟨i,st⟩ := sx_recover g (sx_single g rep) r
  exact ⟨i,st,rep⟩

theorem sc_units (g : sc_base Q e o) (c : sc_cycle Q e o) (a b : X) :
    sc_base Q a b ∧ sc_cycle Q a b ↔
      b=o ∧ DistinctAxis Q a ∧ ∃ D, sc_turn Q D ∧ D e a := by
  obtain ⟨f,h,r⟩ := sc_admissible.mp ⟨g,c⟩
  obtain ⟨i,st,_⟩ := sc_recover.mp ⟨g,c⟩
  have sym (D : X → X → Prop) := ((sc_symmetries st).1 D).trans (sx_symmetry st D)
  exact sc_admissible.trans ((br_unit_orbit h r a b).trans (and_congr Iff.rfl
    (and_congr Iff.rfl (exists_congr fun D => and_congr
      ((br_symmetry h (br_once_of h r) D).trans (sym D).symm) Iff.rfl))))

#print axioms sc_adjoints
#print axioms sc_rotate
#print axioms sc_admissible
#print axioms sc_units
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
