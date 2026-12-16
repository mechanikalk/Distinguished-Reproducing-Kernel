import RelationalMotion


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

/-- Recover the paired operators and the two adjoint laws from the
    direct read and its binary tests at the specified first mark. -/
theorem rl_operators (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (rule : rl_rule (Links K) e f o) :
    ∃ j, Partner K f j ∧ ∃ (r : ReturnsAt K e j o) (v : X),
    SameProbes (Links K) e e v e ∧ ¬ SameRow (Links K) v e ∧
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    (¬ ordered_eq2 (E,Z p) (Z p,Z p)) ∧
    ∃ I : Rc, ordered_phase p I ∧
      (∃ w s t, SameProbes (Links K) e e w e ∧ K w v s ∧ K v w t ∧ I.val s ∧ (neg p I).val t) ∧
      ordered_products p (ordered_scale p I) ∧
      ∀ a : V, ¬ ordered_eq2 a (Z p,Z p) →
        let B := ordered_boost p a
        let C := ordered_compact p (ordered_scale p I a)
        let b := (E,Z p,Z p)
        (¬ eqc (N (B (B b)) b) (N (B b) (B b))) ∧
        (¬ eqc (P (C (C b)) b) (P (C b) (C b))) ∧
        (∀ x, ordered_eq3 (C (C x)) (ordered_act p (neg p E) (B (B x)))) ∧
        ∀ x z,
          eqc (P (B x) z) (P x (B z)) ∧ eqc (P (C x) z) (neg p (P x (C z))) ∧
          eqc (N (B x) z) (neg p (N x (B z))) ∧ eqc (N (C x) z) (N x (C z)) ∧
          eqc (N (B (B x)) z) (N x (B (B z))) ∧ eqc (P (C (C x)) z) (P x (C (C z))) := by
  obtain ⟨_,_,j,pair,input⟩ := rl_selected g part miss rule
  have ne : e≠o := fun eq => (pp_exact.mp input).1.active (eq.symm ▸ (pp_exact.mp input).1.spine.origin)
  have r := (pp_exact.mp input).1
  have d := cl_unmarked.mpr ⟨e,j,o,input⟩
  obtain ⟨v,sv,fresh,_⟩ := st_one r e
  have test := (st_test_iff r r.active sv fresh).mpr (cl_exact.mp d).2
  have turn := ((st_thermal r r.active sv fresh).mp test).1
  refine ⟨j,pair,r,v,sv,fresh,?_,(st_operators r r.active sv fresh).mp turn⟩
  intro zero
  obtain ⟨x,ex,ox⟩ := zero.1
  exact ne ((polar_code_unique (polar_code_one_read (Links K) e) ex).trans
    (polar_code_unique ox (polar_code_zero_read r.spine)))

#print axioms rl_operators
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
