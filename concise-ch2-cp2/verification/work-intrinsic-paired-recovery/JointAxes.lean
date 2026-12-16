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

/-- The three columns of the positive form read the three components. -/
theorem joint_axes (r : ReturnsAt K e f o) (x : W) :
    let z := Z r.spine
    let P := joint_positive r.spine
    eqc (P x (E,z,z)) x.1 ∧ eqc (P x (z,E,z)) x.2.1 ∧ eqc (P x (z,z,E)) x.2.2 := by
  intro z P
  have p := r.spine
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,swap,add0,_,_,_,mul1,_⟩ := polar_code_laws r
  obtain ⟨zs,_,es⟩ := joint_zeros p
  have a0 (a : Rc) := R.trans (swap z a) (add0 a)
  have hz (a : Rc) := R.trans (polar_code_prod p (R.refl a) zs) (joint_mul_zero p a).1
  have he (a : Rc) := R.trans (polar_code_prod p (R.refl a) es) (mul1 a)
  have left (a b : Rc) := R.trans (polar_code_sum p (he a) (hz b)) (add0 a)
  have right (a b : Rc) := R.trans (polar_code_sum p (hz a) (he b)) (a0 b)
  have null := R.trans (polar_code_sum p (hz x.2.1) (hz x.2.2)) (add0 z)
  exact ⟨R.trans (polar_code_sum p (he x.1) null) (add0 _),
    R.trans (polar_code_sum p (hz x.1) (left x.2.1 x.2.2)) (a0 _),
    R.trans (polar_code_sum p (hz x.1) (right x.2.1 x.2.2)) (a0 _)⟩

theorem joint_time (r : ReturnsAt K e f o) (x : W) :
    let z := Z r.spine
    let b := (E,z,z)
    let P := joint_positive r.spine
    let N := joint_negative r.spine
    eqc (N x b) (P x b) ∧ eqc (N b x) (P b x) := by
  intro z b P N
  have p := r.spine
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,add0,_⟩ := polar_code_laws r
  obtain ⟨zs,zn,_⟩ := joint_zeros p
  have hz (a : Rc) := R.trans (polar_code_prod p (R.refl a) zs) (joint_mul_zero p a).1
  have flip {a : Rc} (ha : eqc a z) := R.trans (polar_code_opposite p ha) (R.trans zn (R.symm ha))
  have xx : eqc (ordered_h p x.2 b.2) z :=
    R.trans (polar_code_sum p (hz x.2.1) (hz x.2.2)) (add0 z)
  have yy : eqc (ordered_h p b.2 x.2) z :=
    R.trans (polar_code_sum p (joint_mul_zero p _).2 (joint_mul_zero p _).2) (add0 z)
  exact ⟨polar_code_sum p (R.refl _) (flip xx),polar_code_sum p (R.refl _) (flip yy)⟩

theorem joint_spatial (r : ReturnsAt K e f o) (x : W) (w : V) :
    let q := (Z r.spine,w)
    let P := joint_positive r.spine
    let N := joint_negative r.spine
    eqc (N x q) (neg r.spine (P x q)) ∧ eqc (N q x) (neg r.spine (P q x)) := by
  intro q P N
  have p := r.spine
  have R := polar_code_equivalence (Links K) e
  obtain ⟨zs,zn,_⟩ := joint_zeros p
  have flip {a : Rc} (ha : eqc a (Z p)) (b : Rc) :
      eqc (add p a (neg p b)) (neg p (add p a b)) :=
    R.trans (polar_code_sum p (R.trans ha (R.symm (R.trans (polar_code_opposite p ha) zn))) (R.refl _))
      (R.symm (polar_code_neg_add r a b))
  exact ⟨flip (R.trans (polar_code_prod p (R.refl x.1) zs) (joint_mul_zero p _).1) _,
    flip (joint_mul_zero p _).2 _⟩

#print axioms joint_axes
#print axioms joint_time
#print axioms joint_spatial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
