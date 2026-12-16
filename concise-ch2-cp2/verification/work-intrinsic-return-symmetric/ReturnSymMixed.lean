import ReturnSymSeed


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


/-- For the paired direction the boost square S is self-adjoint
    and the mixed product A is skew-adjoint on both forms. They
    commute, and A squared is the negative of S squared. -/
theorem sy_products (r : ReturnsAt K e f o) {F : Vec → Vec}
    (law : ordered_products r.spine F) (v : Vec) :
    let p := r.spine
    let B := ordered_boost p v
    let C := ordered_compact p (F v)
    let S := fun x => B (B x)
    let A := fun x => C (B x)
    (∀ x, ordered_eq3 (A (S x)) (S (A x)) ∧
      ordered_eq3 (A (A x)) (ordered_act p (ng p Ec) (S (S x)))) ∧
    ∀ t : Bool, let H := cond t (joint_positive p) (joint_negative p)
      ∀ x y, eqc (H (S x) y) (H x (S y)) ∧
        eqc (H (A x) y) (ng p (H x (A y))) := by
  intro p B C S A
  have T := ordered_triple (Links K) e
  have bc := law.1 v v
  constructor
  · intro x
    exact ⟨T.trans (bc (B (B x))) (ordered_B_congr p v (bc (B x))),
      T.trans (ordered_C_congr p ((ordered_pair _ _).refl (F v)) (T.symm (bc (B x))))
        (law.2 v v (B (B x)))⟩
  intro t H x y
  have s := pp_self_square r false v x y
  have a := ge_skew_product r bc x y
  cases t
  · exact ⟨s.2,a.2⟩
  exact ⟨s.1,a.1⟩

/-- The first coordinates of S and A at the base give the phase
    by a ratio. The denominator is nonzero for every live direction. -/
theorem sy_ratio_phase (r : ReturnsAt K e f o) {I : Rc} (ph : ordered_phase r.spine I)
    {v u : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    (iu : ordered_eq2 u (ordered_scale r.spine I v)) :
    let p := r.spine
    let base := (Ec,Zc p,Zc p)
    let B := ordered_boost p v
    let C := ordered_compact p u
    let s := (B (B base)).1
    let a := (C (B base)).1
    ¬ eqc s (Zc p) ∧ ¬ eqc a (Zc p) ∧
      ∀ j, eqc a (polar_code_mul p j s) ↔ eqc j I := by
  intro p base B C s a
  have R := polar_code_equivalence (Links K) e
  have norm : eqc s (ordered_h p v v) :=
    ordered_h_congr p (joint_at_base r false v).2 ((ordered_pair _ _).refl v)
  have nz := fun z : eqc s (Zc p) => joint_nonzero r live (R.trans (R.symm norm) z)
  have rot := (ordered_rotate r ph.1 iu (B base)).1
  have read (j : Rc) : eqc a (polar_code_mul p j s) ↔ eqc j I :=
    ⟨fun eq => joint_scalar_cancel p nz (R.trans (R.symm eq) rot),
      fun eq => R.trans rot (polar_code_prod p (R.symm eq) (R.refl s))⟩
  refine ⟨nz,?_,read⟩
  intro zero
  exact ordered_phase_nonzero r ph (R.symm ((read _).mp
    (R.trans zero (R.symm (joint_mul_zero p s).2))))

#print axioms sy_products
#print axioms sy_ratio_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
