import JointBasics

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

/-- Nonzero velocity makes evaluation on that velocity faithful. -/
theorem joint_nonzero (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    ¬ eqc (ordered_h r.spine v v) (Z r.spine) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,aniso,_⟩ := polar_code_laws r
  exact fun h => live (aniso v.1 v.2 h)

theorem joint_scalar_cancel (p : Spine (Links K) e f o) {n a b : Rc}
    (nz : ¬ eqc n (Z p)) (eq : eqc (mul p a n) (mul p b n)) : eqc a b := by
  obtain ⟨_,_,nn,_⟩ := n.property
  obtain ⟨_,_,aa,_⟩ := a.property
  obtain ⟨_,_,bb,_⟩ := b.property
  obtain ⟨_,l,h⟩ := eq
  have live := fun z => nz ((polar_code_iff nn (polar_code_zero_read p)).mpr (p.pin z))
  exact (polar_code_iff aa bb).mpr
    (p.cancel_right live ((polar_code_mul_read p aa nn).mp l) ((polar_code_mul_read p bb nn).mp h))

theorem joint_scale_pin (r : ReturnsAt K e f o) {v : V} {a b : Rc}
    (nz : ¬ eqc (ordered_h r.spine v v) (Z r.spine))
    (eq : ordered_eq2 (ordered_scale r.spine a v) (ordered_scale r.spine b v)) :
    eqc a b := by
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  exact joint_scalar_cancel r.spine nz (R.trans (R.symm (ordered_h_linear r a v v).1)
    (R.trans (ordered_h_congr r.spine eq (P.refl v)) (ordered_h_linear r b v v).1))

theorem joint_factor (r : ReturnsAt K e f o) (a b : Rc) (v : V) :
    let p := r.spine
    ordered_eq2 (ordered_scale p a (ordered_scale p b v)) (ordered_scale p (mul p b a) v) := by
  intro p
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,_,_,assoc,comm,_⟩ := polar_code_laws r
  have h (c : Rc) := R.trans (R.symm (assoc a b c)) (polar_code_prod p (comm a b) (R.refl c))
  exact ⟨h v.1,h v.2⟩

/-- Solve the mixed projection for the direction without a unit
    convention or a chosen axis. -/
theorem joint_ratio (r : ReturnsAt K e f o) {v w : V} {n m : Rc}
    (nz : ¬ eqc n (Z r.spine))
    (h : ordered_eq2 (ordered_scale r.spine n w) (ordered_scale r.spine m v)) :
    ∃ a, eqc (mul r.spine a n) m ∧ ordered_eq2 w (ordered_scale r.spine a v) := by
  let p := r.spine
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  obtain ⟨_,_,_,_,assoc,comm,mul1,_,inv,_⟩ := polar_code_laws r
  let i := polar_code_inv p n
  have rev := inv n nz
  have eq := R.trans (assoc m i n) (R.trans (polar_code_prod p (R.refl m)
    (R.trans (comm i n) rev)) (mul1 m))
  have a := P.trans (joint_factor r i n w) (ordered_one r rev w)
  have b := ordered_scale_congr p (R.refl i) h
  exact ⟨mul p m i,eq,P.trans (P.symm a) (P.trans b (joint_factor r i m v))⟩

#print axioms joint_nonzero
#print axioms joint_scalar_cancel
#print axioms joint_scale_pin
#print axioms joint_factor
#print axioms joint_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
