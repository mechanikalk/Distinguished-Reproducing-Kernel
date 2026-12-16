import ReturnContactOrientation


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
local notation "eqc" => polar_code_eq
local notation "Vec" => (Rc × Rc)
local notation "Vec3" => (Rc × Rc × Rc)
local notation "Zc" => polar_code_zero
local notation "Ec" => polar_code_one (Links K) e
local notation "ng" => polar_code_neg
local notation "Sc" => polar_code_carrier Q e
local notation "Wc" => (Sc × Sc × Sc)


/-- A nonzero comparison with v detects a live direction constructively. -/
theorem ct_live (r : ReturnsAt K e f o) {v x : Vec}
    (nx : ¬ eqc (ordered_h r.spine x v) (Zc r.spine)) :
    ¬ ordered_eq2 v (Zc r.spine,Zc r.spine) := by
  intro eq
  have p := r.spine
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,zero,_⟩ := polar_code_laws r
  exact nx (R.trans (ordered_h_congr p ((ordered_pair (Links K) e).refl x) eq)
    (R.trans (polar_code_sum p
      (R.trans (polar_code_prod p (R.refl x.1) (joint_zeros p).1) (joint_mul_zero p x.1).1)
      (R.trans (polar_code_prod p (R.refl x.2) (joint_zeros p).1) (joint_mul_zero p x.2).1))
      (zero _)))

theorem ct_nonzero (r : ReturnsAt K e f o) {a b : Rc}
    (na : ¬ eqc a (Zc r.spine)) (nb : ¬ eqc b (Zc r.spine)) :
    ¬ eqc (polar_code_mul r.spine a b) (Zc r.spine) :=
  fun z => na (joint_scalar_cancel r.spine nb
    ((polar_code_equivalence (Links K) e).trans z ((polar_code_equivalence (Links K) e).symm
      (joint_mul_zero r.spine b).2)))

/-- If a multiple of w reproduces a nonzero multiple of v, its
    coefficient cannot vanish. No live condition on w is supplied. -/
theorem ct_coefficient (r : ReturnsAt K e f o) {m n : Rc} {v w : Vec}
    (lv : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)) (nz : ¬ eqc n (Zc r.spine))
    (eq : ordered_eq2 (ordered_scale r.spine m w) (ordered_scale r.spine n v)) :
    ¬ eqc m (Zc r.spine) := by
  intro bad
  have p := r.spine
  have P := ordered_pair (Links K) e
  have z (u : Vec) : ordered_eq2 (ordered_scale p (Zc p) u) (Zc p,Zc p) :=
    ⟨(joint_mul_zero p u.1).2,(joint_mul_zero p u.2).2⟩
  exact nz (ct_cancel r lv (P.trans (P.symm eq) (P.trans
    (ordered_scale_congr p bad (P.refl w)) (P.trans (z w) (P.symm (z v))))))

#print axioms ct_live
#print axioms ct_nonzero
#print axioms ct_coefficient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
