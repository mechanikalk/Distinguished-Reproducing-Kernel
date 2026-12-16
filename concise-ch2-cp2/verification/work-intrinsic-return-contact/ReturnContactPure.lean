import ReturnContactProbe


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


/-- The reading is equivalent to global self-adjoint and skew-adjoint
    laws, commutation and opposite squares, for the actual v and w. -/
theorem ct_pure (r : ReturnsAt K e f o) {v w : Vec} {x : Vec3}
    (nx : ¬ eqc (ordered_h r.spine x.2 v) (Zc r.spine)) :
    let p := r.spine
    let B := ordered_boost p v
    let C := ordered_compact p
    let S := fun y => B (B y)
    let A := fun y => C w (C v y)
    ct_probe p v w x ↔
      (∀ y, ordered_eq3 (A (S y)) (S (A y)) ∧
        ordered_eq3 (A (A y)) (ordered_act p (ng p Ec) (S (S y)))) ∧
      ∀ t : Bool, let H := cond t (joint_positive p) (joint_negative p)
        ∀ y z, eqc (H (S y) z) (H y (S z)) ∧
          eqc (H (A y) z) (ng p (H y (A z))) := by
  intro p B C S A
  constructor
  · intro obs
    obtain ⟨a,ph,av⟩ := ct_extract r nx obs
    have P := ordered_pair (Links K) e
    have T := ordered_triple (Links K) e
    have R := polar_code_equivalence (Links K) e
    have law := ordered_words r (d := ordered_scale p a) ph (fun _ => P.refl _)
    obtain ⟨sq,forms⟩ := mi_pure r law v
    let J := fun y => C (ordered_scale p a v) (C v y)
    have step {y z : Vec3} (yz : ordered_eq3 y z) : ordered_eq3 (A y) (J z) :=
      ordered_C_congr p av (ordered_C_congr p (P.refl v) yz)
    have same (y : Vec3) := step (T.refl y)
    constructor
    · intro y
      exact ⟨T.trans (same (S y)) (T.trans (sq y).1
          (T.symm (ordered_B_congr p v (ordered_B_congr p v (same y))))),
        T.trans (step (same y)) (sq y).2⟩
    intro t H y z
    have h := (forms t y z).2
    have left := joint_congr p (same y) (T.refl z)
    have right := joint_congr p (T.refl y) (same z)
    refine ⟨(forms t y z).1,?_⟩
    cases t
    · exact R.trans left.2 (R.trans h (polar_code_opposite p (R.symm right.2)))
    exact R.trans left.1 (R.trans h (polar_code_opposite p (R.symm right.1)))
  exact fun h => (h.1 x).2.2

#print axioms ct_pure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
