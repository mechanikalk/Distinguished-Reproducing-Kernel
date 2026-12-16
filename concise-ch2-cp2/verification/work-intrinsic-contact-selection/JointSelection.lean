import JointPair
import JointLinear
import JointClosureFresh
import JointHullFixed
import JointThreshold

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
variable {e f o : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode Ordered Positive ScriptSign
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

local notation "V" => (Rc × Rc)
local notation "W" => (Rc × Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "mul" => polar_code_mul
local notation "add" => polar_code_add
local notation "neg" => polar_code_neg
local notation "star" => polar_code_star

variable {c : Bool}

/-- All tests use one table and one marking. No exponent, phase,
    square-root assumption, operator, or prescribed temperature below
    the ceiling occurs on the right. -/
theorem joint_selection :
    (ReturnsAt K e f o ∧ script_sign_history K) ↔
      DiagonalClosed (Links K) K e f o ∧
      (∀ a b, K e e a → K e e b → a=b) ∧
      joint_bound K e f o ∧ ¬ Temperature.Decays K e f 1 1 ∧
      positive_four K e f o ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response K e f x (n+n+1) (m+m) w := by
  constructor
  · rintro ⟨r,hist⟩
    obtain ⟨g,one,cap,hot⟩ := joint_threshold.mp r
    obtain ⟨four,ladder⟩ := (positive_joint_iff r).mp ((script_sign_history_iff r).mp hist)
    exact ⟨g,one,cap,hot,four,fun x => (joint_closure_temperature r x).mp
      ((positive_ladder_iff r).mp ladder x)⟩
  rintro ⟨g,one,cap,hot,four,heat⟩
  have r := joint_threshold.mpr ⟨g,one,cap,hot⟩
  exact ⟨r,(script_sign_history_iff r).mpr ((positive_joint_iff r).mpr
    ⟨four,(positive_ladder_iff r).mpr fun x => (joint_closure_temperature r x).mpr (heat x)⟩)⟩

/-- The operator test and the thermal approach to the ceiling
    together give precisely the unmarked growth condition. -/
theorem joint_pair_iff (r : ReturnsAt K e f o) :
    script_sign_history K ↔
    (∃ D T : W → W → Prop, (∀ x, ∃ y, D x y) ∧ (∀ x, ∃ y, T x y) ∧
      joint_tests r.spine false D ∧ joint_tests r.spine true T ∧ joint_trace r.spine D T) ∧
    ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
      ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w := by
  constructor
  · intro hist
    exact ⟨(joint_cycle r).mp ((script_sign_classify r).mp hist).1,
      ((joint_closure_ceiling r).mp hist).2⟩
  rintro ⟨pair,heat⟩
  refine (script_sign_classify r).mpr ⟨(joint_cycle r).mpr pair,?_⟩
  intro x
  obtain ⟨k,_,w,h⟩ := heat x 0
  rw [Nat.pow_succ,Nat.mul_two] at h
  exact (joint_closure_temperature r x).mpr ⟨2^k,2^k,w,Nat.pow_pos (Nat.succ_pos _),
    Nat.le.refl,h⟩

/-- Every point has a representative in the first hull and all
    radial fixed states. The second chart uses actual reciprocal
    contacts, independent of any analytic closure postulate. -/
theorem joint_represent (r : ReturnsAt K e f o) (hist : script_sign_history K) (x : X) :
    ∃ y, Range.Hull K (Growth.Stage K 1) y ∧
      (∀ S, Range.Fixed K S → S y) ∧
      (x=y ∨ (Partner K y x ∧ OppositeContact (Links K) y x ∧
        ∀ z, Partner K y z → OppositeContact (Links K) y z → SameRow (Links K) x z)) := by
  rcases ((joint_hull_history r).mp hist).2 x with hx|⟨y,hy,m,c⟩
  · exact ⟨x,hx,fun _ fix => Range.contains r fix 1 x hx,.inl rfl⟩
  obtain ⟨n,d⟩ := joint_hull_back r m c
  exact ⟨y,hy,fun _ fix => Range.contains r fix 1 y hy,
    .inr ⟨n,d,fun _ => joint_hull_row r n d⟩⟩

#print axioms joint_selection
#print axioms joint_pair_iff
#print axioms joint_represent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
