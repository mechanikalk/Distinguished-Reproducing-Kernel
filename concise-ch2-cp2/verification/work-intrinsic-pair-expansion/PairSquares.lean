import PairEntry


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


/-- Two transfers of the same generator cancel its sign, on both forms. -/
theorem pp_self_square (r : ReturnsAt K e f o) (c : Bool) (v : V) (x y : W) :
    let p := r.spine
    let D := joint_generator p c v
    let P := joint_positive p
    let N := joint_negative p
    eqc (P (D (D x)) y) (P x (D (D y))) ∧
    eqc (N (D (D x)) y) (N x (D (D y))) := by
  intro p D P N
  have R := polar_code_equivalence (Links K) e
  have twice {a b d : Rc} (l : eqc a (neg p b)) (h : eqc b (neg p d)) : eqc a d :=
    R.trans l (R.trans (polar_code_opposite p h) (polar_code_neg_neg r d))
  obtain ⟨a,b⟩ := joint_realize r c v (D x) y
  obtain ⟨d,g⟩ := joint_realize r c v x (D y)
  cases c
  · exact ⟨R.trans a d,twice b g⟩
  exact ⟨twice a d,R.trans b g⟩

/-- On the form native to each geometry, the generator is skew and
    its square is self-adjoint. The first coordinate of the squared
    action at the base gives opposite nonzero values. -/
theorem pp_squares (h : pp_input K e f o) :
    ∃ r : ReturnsAt K e f o, let p := r.spine
      let P := joint_positive p
      let N := joint_negative p
      let base := (E,Z p,Z p)
      let zero := (Z p,Z p,Z p)
      ∃ i, ordered_phase p i ∧ ∀ v : V, ¬ ordered_eq2 v (Z p,Z p) →
        let B := ordered_boost p v
        let C := ordered_compact p (ordered_scale p i v)
        let b := B (B base)
        let c := C (C base)
        ¬ ordered_eq3 b zero ∧ ¬ ordered_eq3 c zero ∧ ¬ ordered_eq3 b c ∧
        eqc b.1 (ordered_h p v v) ∧ eqc c.1 (neg p (ordered_h p v v)) ∧
        (∀ x, ordered_eq3 (C (C x)) (ordered_act p (neg p E) (B (B x)))) ∧
        ∀ x y, eqc (N (B x) y) (neg p (N x (B y))) ∧
          eqc (N (B (B x)) y) (N x (B (B y))) ∧
          eqc (P (C x) y) (neg p (P x (C y))) ∧
          eqc (P (C (C x)) y) (P x (C (C y))) := by
  obtain ⟨r,_⟩ := pp_exact.mp h
  obtain ⟨_,d,s,t,_,_,de,_,⟨a,b,ab,ba,st,_⟩,_,ad,_⟩ := pp_two h
  let i := polar_code_of s ad.radial
  have ph := (pp_phase_read r de (show i.val s from rfl)).mpr ⟨a,b,t,o,ab,ba,st,de⟩
  refine ⟨r,i,ph,?_⟩
  intro v live B C b' c
  let p := r.spine
  let w := ordered_scale p i v
  have R := polar_code_equivalence (Links K) e
  have S := ordered_pair (Links K) e
  have scale := S.refl w
  obtain ⟨_,_,norm⟩ := (mf_orthogonal r live).mpr ⟨i,ph,scale⟩
  have prod := (ordered_products_iff r (ordered_scale p i)).mpr ⟨i,ph,fun _ => S.refl _⟩
  have l : eqc b'.1 (ordered_h p v v) :=
    ordered_h_congr p (joint_at_base r false v).2 (S.refl v)
  have m : eqc c.1 (neg p (ordered_h p v v)) := polar_code_opposite p
    (R.trans (ordered_h_congr p (joint_at_base r true w).2 (S.refl w)) norm)
  have nz := joint_nonzero r live
  refine ⟨fun z => nz (R.trans (R.symm l) z.1),?_,?_,l,m,prod.2 v v,?_⟩
  · intro z
    have bad := R.trans (R.symm m) z.1
    exact nz (R.trans (R.symm (polar_code_neg_neg r _))
      (R.trans (polar_code_opposite p bad) (joint_zeros p).2.1))
  · exact fun eq => nz (joint_no_double p (R.trans (R.symm l) (R.trans eq.1 m)))
  intro x y
  exact ⟨(joint_realize r false v x y).2,(pp_self_square r false v x y).2,
    (joint_realize r true w x y).1,(pp_self_square r true w x y).1⟩

#print axioms pp_self_square
#print axioms pp_squares
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
