import LocalOperators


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
local notation "mul" => polar_code_mul
local notation "star" => polar_code_star
local notation "add" => polar_code_add


local notation "W" => (Rc × Rc × Rc)
local notation "A" => (Bool × V)
/-- A closed witness on one table. The base moves under both
    operators and separates their images. The four adjoint equations
    use two specified forms on exactly the same space. -/
theorem lg_witness :
    ∃ (Y : Type) (T : Y → Y → Y → Prop) (a b c : Y), lg_input T a b c ∧
      ∃ r : ReturnsAt T a b c, let p := r.spine
        let one := polar_code_one (Links T) a
        let v := (one,Z p)
        let base := (one,Z p,Z p)
        let zero := (Z p,Z p,Z p)
        let P := joint_positive p
        let N := joint_negative p
        ∃ i, ordered_phase p i ∧
          let B := ordered_boost p v
          let C := ordered_compact p (ordered_scale p i v)
          ¬ ordered_eq3 (B base) zero ∧ ¬ ordered_eq3 (C base) zero ∧
          ¬ ordered_eq3 (B base) (C base) ∧
          (∀ x y, eqc (P (B x) y) (P x (B y)) ∧ eqc (P (C x) y) (neg p (P x (C y))) ∧
            eqc (N (B x) y) (neg p (N x (B y))) ∧ eqc (N (C x) y) (N x (C y))) ∧
          ∀ x, ordered_eq3 (C x) (ordered_act p i (B x)) ∧
            ordered_eq3 (C (B x)) (B (C x)) ∧
            ordered_eq3 (C (C x)) (ordered_act p (neg p one) (B (B x))) := by
  obtain ⟨Y,T,a,b,c,d,_⟩ := lg_exists
  obtain ⟨r,live,_,i,ph,prod,test,_⟩ := lg_operators d
  let p := r.spine
  let v := (polar_code_one (Links T) a,Z p)
  let w := ordered_scale p i v
  have R := polar_code_equivalence (Links T) a
  have S := ordered_pair (Links T) a
  have u := (joint_at_base r false v).2
  have t := (joint_at_base r true w).2
  obtain ⟨_,orth,_,_,nz,rot,_⟩ := test v live
  refine ⟨Y,T,a,b,c,d,r,i,ph,fun h => live (S.trans (S.symm u) h.2),
    fun h => mf_live r ph live (S.trans (S.symm t) h.2),?_,?_,?_⟩
  · intro same
    have vw : ordered_eq2 v w := S.trans (S.symm u) (S.trans same.2 t)
    exact nz (joint_no_double p (R.trans orth
      (polar_code_opposite p (ordered_h_congr p (S.symm vw) vw))))
  · intro x y
    obtain ⟨bp,bn⟩ := joint_realize r false v x y
    obtain ⟨cp,cn⟩ := joint_realize r true w x y
    exact ⟨bp,cp,bn,cn⟩
  intro x
  exact ⟨rot x,prod.1 v v x,prod.2 v v x⟩

#print axioms lg_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
