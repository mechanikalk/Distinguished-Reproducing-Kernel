import ReturnMidSquare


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

/-- Compare two applications on the marked spatial ray. The left
    word is entirely compact, the right word entirely hyperbolic. -/
def mi_quarter (p : Spine Q e f o) (u : polar_code_carrier Q e × polar_code_carrier Q e) :=
  let E := polar_code_one Q e
  let U := (E,Zc p)
  let z := (Zc p,U)
  let B := ordered_boost p U
  let S := fun x => B (B x)
  let A := fun x => ordered_compact p u (ordered_compact p U x)
  ordered_eq2 (A (A z)).2 (ordered_act p (ng p E) (S (S z))).2

/-- No adjoint sign, orthogonality or normalization premise is used.
    The first reading forces the phase and the second fixes the line. -/
theorem mi_quarter_iff (r : ReturnsAt K e f o) (u : Vec) :
    mi_quarter r.spine u ↔ ordered_phase r.spine u.1 ∧ eqc u.2 (Zc r.spine) := by
  let p := r.spine
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  obtain ⟨_,_,_,_,_,comm,mul1,_⟩ := polar_code_laws r
  have left := mi_square r u
  have right := P.trans (ordered_scale_congr p (R.refl (ng p Ec)) (mi_unit_square r))
    (show ordered_eq2 _ (ng p Ec,Zc p) from ⟨mul1 _,(joint_mul_zero p _).1⟩)
  constructor
  · intro h
    have both := P.trans (P.symm left) (P.trans h right)
    have ph := mi_root r both.1
    exact ⟨ph,joint_scalar_cancel p (ordered_phase_nonzero r ph)
      (R.trans (comm _ _) (R.trans both.2 (R.symm (joint_mul_zero p _).2)))⟩
  rintro ⟨ph,z⟩
  exact P.trans left (P.trans (show ordered_eq2 (ordered_scale p u.1 u) (ng p Ec,Zc p) from ⟨ph.2,R.trans (polar_code_prod p (R.refl u.1) z)
    (joint_mul_zero p _).1⟩) (P.symm right))

theorem mi_quarter_full (r : ReturnsAt K e f o) :
    (∃ u, mi_quarter r.spine u) ↔ ∃ d, ordered_products r.spine d := by
  constructor
  · rintro ⟨u,q⟩
    exact ⟨ordered_scale r.spine u.1,(ordered_products_iff r _).mpr
      ⟨_,((mi_quarter_iff r u).mp q).1,fun _ => (ordered_pair _ _).refl _⟩⟩
  rintro ⟨d,h⟩
  obtain ⟨a,ph,_⟩ := (ordered_products_iff r d).mp h
  exact ⟨(a,Zc r.spine),(mi_quarter_iff r _).mpr ⟨ph,(polar_code_equivalence _ _).refl _⟩⟩

#print axioms mi_quarter
#print axioms mi_quarter_iff
#print axioms mi_quarter_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
