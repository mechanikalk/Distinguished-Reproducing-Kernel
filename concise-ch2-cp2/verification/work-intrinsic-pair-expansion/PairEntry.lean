import PairOperators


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


/-- Store the five inputs, their recovery rules and consequences in
    the same table at any finite depth, including the readback law. -/
theorem pp_record (n : Nat) :
    let R := fold_record K n
    pp_input K e f o ↔
      R (OrbitEquation K e f o) ∧ R (pp_axis K e o) ∧ R (lg_near K e) ∧
      R (px_cross K e f) ∧ R (pp_symmetric K e) ∧
      R (ReturnsAt K e f o) ∧ R (pp_grows K e o) ∧ R (Start (Links K) e f o) ∧
      R (Expands K K) ∧ R (pp_input K e f o ↔ ReturnsAt K e f o ∧ script_sign_history K) ∧
      R (pp_input K e f o ↔ ReturnsAt K e f o ∧ pp_grows K e o) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P) := by
  intro R
  constructor
  · intro d
    obtain ⟨r,grow⟩ := pp_growth.mp d
    obtain ⟨start,_,_,_,_,ex,_⟩ := lg_geometry (pp_local.mp d)
    obtain ⟨g,ax,near,c,s⟩ := d
    have put := fold_write r n
    exact ⟨put _ g,put _ ax,put _ near,put _ c,put _ s,put _ r,put _ grow,put _ start,
      put _ ex,put _ pp_exact,put _ pp_growth,(fold_rules r n).1⟩
  rintro ⟨g,ax,near,c,s,_⟩
  exact ⟨fold_read n _ g,fold_read n _ ax,fold_read n _ near,fold_read n _ c,fold_read n _ s⟩

/-- One closed model with both signs and a phase obtained at a pole. -/
theorem pp_existence :
    ∃ (Y : Type) (T : Y → Y → Y → Prop) (a b c : Y), pp_input T a b c ∧
      pp_grows T a c ∧ (∀ n, fold_record T n (pp_input T a b c)) ∧
      ∃ r : ReturnsAt T a b c, let p := r.spine
        let one := polar_code_one (Links T) a
        let v := (one,Z p)
        let base := (one,Z p,Z p)
        let zero := (Z p,Z p,Z p)
        let P := joint_positive p
        let N := joint_negative p
        ∃ i, ordered_phase p i ∧
          (∃ x d s y z t, T x a d ∧ T a x d ∧ T d a c ∧ i.val s ∧
            T y z s ∧ T z y t ∧ T s t c) ∧
          let B := ordered_boost p v
          let C := ordered_compact p (ordered_scale p i v)
          ¬ ordered_eq3 (B base) zero ∧ ¬ ordered_eq3 (C base) zero ∧
          ¬ ordered_eq3 (B base) (C base) ∧
          (∀ x y, eqc (P (B x) y) (P x (B y)) ∧ eqc (P (C x) y) (neg p (P x (C y))) ∧
            eqc (N (B x) y) (neg p (N x (B y))) ∧ eqc (N (C x) y) (N x (C y))) ∧
          ∀ x, ordered_eq3 (C x) (ordered_act p i (B x)) ∧
            ordered_eq3 (C (B x)) (B (C x)) ∧
            ordered_eq3 (C (C x)) (ordered_act p (neg p one) (B (B x))) := by
  obtain ⟨Y,T,a,b,c,old,r,i,ph,rest⟩ := lg_witness
  have h := pp_local.mpr old
  obtain ⟨x,d,xa,ax,da,_⟩ := pp_pole r
  obtain ⟨s,_,si,_⟩ := i.property
  obtain ⟨y,z,t,u,yz,zy,st,du⟩ := (pp_phase_read r da si).mp ph
  have uc := datum_functional r.datum _ _ _ _ du da
  exact ⟨Y,T,a,b,c,h,(pp_growth.mp h).2,fun n => fold_write r n _ h,r,i,ph,
    ⟨x,d,s,y,z,t,xa,ax,da,si,yz,zy,uc ▸ st⟩,rest⟩

/-- One can meet all four return conditions and have asymmetric
    comparisons and expansion, yet fail the symmetric input test. -/
theorem pp_model_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      (∀ x y, ∃ z, K x y z) ∧ OrbitEquation K e f o ∧ pp_axis K e o ∧
      lg_near K e ∧ px_cross K e f ∧ ReturnsAt K e f o ∧ Expands K K ∧
      (∃ a b u v, K a b u ∧ K b a v ∧ u≠v) ∧ ¬ pp_symmetric K e ∧ ¬ pp_grows K e o := by
  obtain ⟨X,K,e,f,o,total,r,_,near,_,asym,_,no⟩ := lg_gap
  have ax := pp_axis_of r
  have c := px_cross_of_return r
  have fail : ¬ pp_input K e f o := fun h => no (pp_local.mp h).2.1
  have ex : Expands K K := Release.expands (datum_full r.datum) (fun _ _ _ => Iff.rfl)
  exact ⟨X,K,e,f,o,total,r.2,ax,near,c,r,ex,asym,fun h => fail ⟨r.2,ax,near,c,h⟩,
    fun h => fail (pp_growth.mpr ⟨r,h⟩)⟩

/-- All tests except the coupled motion survive doubling the
    transverse mark. The refinement and growth tests survive as well. -/
theorem pp_scale_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o i t : X),
      pp_input K e f o ∧ Plus (Links K) e f e e t ∧ Grid (Links K) e f o t i ∧
      OrbitEquation K e i o ∧ pp_axis K e o ∧ lg_near K e ∧ pp_symmetric K e ∧
      pp_grows K e o ∧ Expands K (SaturatedRead K e i (JointRead K e i o)) ∧
      ¬ px_cross K e i ∧ ¬ ReturnsAt K e i o := by
  obtain ⟨X,K,e,f,o,i,t,h,two,gi,ex,_,near,_,nc,no⟩ := px_gap
  have d := pp_local.mpr h
  exact ⟨X,K,e,f,o,i,t,d,two,gi,(Release.recover ex).1,d.2.1,near,d.2.2.2.2,
    (pp_growth.mp d).2,ex,nc,no⟩

#print axioms pp_record
#print axioms pp_existence
#print axioms pp_model_gap
#print axioms pp_scale_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
