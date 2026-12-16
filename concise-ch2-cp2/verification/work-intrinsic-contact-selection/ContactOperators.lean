import ContactPhase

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

variable {T : X → X → Prop}

/-- The actual middle point represents a single phase. It connects
    the two signed adjoints in every direction and for every product
    order. Equality here is agreement of recovered scalar codes. -/
theorem contact_operators (r : ReturnsAt K e f o) (g : Dilation (Links K) T)
    (ex : T e x) (xw : T x w) (hit : Links K w e) :
    let p := r.spine
    let a := polar_code_of x (g.ray ex)
    ordered_phase p a ∧ ordered_products p (ordered_scale p a) ∧
    ∀ v, let u := ordered_scale p a v
      let B := ordered_boost p v
      let C := ordered_compact p u
      (∀ y z, joint_read p false y (B y) z (B z) ∧ joint_read p true y (C y) z (C z)) ∧
      (∀ y, ordered_eq3 (C y) (ordered_act p a (B y))) ∧
      (¬ ordered_eq2 v (Z p,Z p) → ∀ s, let t := (s,v)
        eqc (ordered_h p u v) (neg p (ordered_h p v u)) ∧
        ordered_eq2 (C (C t)).2 (ordered_act p (neg p E) (B (B t))).2) := by
  intro p a
  obtain ⟨y,out⟩ := contact_phase_read r g ex xw hit
  have ax : a.val x := rfl
  have ny := (polar_code_neg_read p ax).mpr ((Cycle.output_iff r).mp out).2.2
  have ph := (ordered_phase_read r ax ny).mpr out
  have P := ordered_pair (Links K) e
  refine ⟨ph,ordered_words r ph (fun u => P.refl _),?_⟩
  intro v u B C
  exact ⟨fun y z => ⟨joint_realize r false v y z,joint_realize r true u y z⟩,
    ordered_rotate r ph.1 (P.refl u),fun live s =>
      (joint_orthogonal r live u s).mpr ⟨a,ph,P.refl u⟩⟩

/-- Separate the one phase contact from the thermal part of the
    whole-table requirement. Both conditions refer to the same return. -/
theorem contact_thermal (r : ReturnsAt K e f o) (eq : Equivalent Q (Links K)) :
    contact_repeat Q ↔
      (∃ T x w, Dilation Q T ∧ T e x ∧ T x w ∧ Q w e) ∧
      ∀ y (N : Nat), ∃ k : Nat, N ≤ k ∧
        ∃ w, Temperature.Response K e f y (2^(k+1)+1) (2^(k+1)) w := by
  exact (contact_incidence r eq).trans ((joint_pair_iff r).trans
    (and_congr ((joint_cycle r).symm.trans (contact_phase r eq).symm) Iff.rfl))

theorem contact_operators_of_repeat (r : ReturnsAt K e f o)
    (test : contact_repeat (Links K)) :
    ∃ T x w, Dilation (Links K) T ∧ T e x ∧ T x w ∧ Links K w e := by
  obtain ⟨D,m,d,em,me⟩ := contact_antipode r.spine (geometry r).2.1
  exact test D d _ _ _ em me

#print axioms contact_operators
#print axioms contact_thermal
#print axioms contact_operators_of_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
