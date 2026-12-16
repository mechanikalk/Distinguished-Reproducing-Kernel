import ReturnMidWords
import ReturnMidTurn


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

/-- The self-adjoint word uses only hyperbolic generators.
    The skew-adjoint word uses only compact generators.
    They commute and have opposite squares on all inputs. -/
theorem mi_pure (r : ReturnsAt K e f o) {F : Vec → Vec}
    (law : ordered_products r.spine F) (v : Vec) :
    let p := r.spine
    let B := ordered_boost p v
    let C := ordered_compact p
    let S := fun x => B (B x)
    let A := fun x => C (F v) (C v x)
    (∀ x, ordered_eq3 (A (S x)) (S (A x)) ∧
      ordered_eq3 (A (A x)) (ordered_act p (ng p Ec) (S (S x)))) ∧
    ∀ t : Bool, let H := cond t (joint_positive p) (joint_negative p)
      ∀ x y, eqc (H (S x) y) (H x (S y)) ∧
        eqc (H (A x) y) (ng p (H x (A y))) := by
  intro p B C S A
  let T := fun x => C (F v) (B x)
  have E := ordered_triple (Links K) e
  have R := polar_code_equivalence (Links K) e
  have w := mi_words r (F v) v
  obtain ⟨sq,forms⟩ := sy_products r law v
  constructor
  · intro x
    have h := E.trans (w (S x)).1 (mi_reflect_congr p (sq x).1)
    have k := E.trans (ordered_B_congr p v (ordered_B_congr p v (w x).1)) (w (T x)).2.2
    exact ⟨E.trans h (E.symm k), E.trans (mi_word_square r (F v) v x) (sq x).2⟩
  intro t H x y
  have a := joint_congr p (w x).1 (E.refl y)
  have b := joint_congr p (E.refl x) (w y).1
  have f := mi_forms r (T x) y
  have g := mi_forms r x (T y)
  refine ⟨(forms t x y).1,?_⟩
  cases t
  · exact R.trans (R.trans a.2 f.2.2.1) (R.trans (forms true x y).2
      (polar_code_opposite p (R.symm (R.trans b.2 g.2.2.2))))
  exact R.trans (R.trans a.1 f.1) (R.trans (forms false x y).2
    (polar_code_opposite p (R.symm (R.trans b.1 g.2.1))))

/-- A common nonzero reading at the base detects the orientation.
    The scalar component of the reflected word is unchanged. -/
theorem mi_ratio (r : ReturnsAt K e f o) {I : Rc} (ph : ordered_phase r.spine I)
    {v : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)) :
    let p := r.spine
    let base := (Ec,Zc p,Zc p)
    let B := ordered_boost p v
    let C := ordered_compact p
    let s := (B (B base)).1
    let a := (C (ordered_scale p I v) (C v base)).1
    ¬ eqc s (Zc p) ∧ ¬ eqc a (Zc p) ∧
      ∀ j, eqc a (polar_code_mul p j s) ↔ eqc j I :=
  sy_ratio_phase r ph live ((ordered_pair _ _).refl _)

#print axioms mi_pure
#print axioms mi_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
