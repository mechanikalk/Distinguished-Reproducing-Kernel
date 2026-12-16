import SymmetryTrackOperators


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

/-- All four adjoint identities and the response at every point
    still leave the simultaneous product constraint independent.
    No direction map at all, linear or otherwise, works here. -/
theorem sx_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    let B := ordered_boost p
    let C := ordered_compact p
    sx_env (Links K) e o ∧ sx_return (Links K) e ∧ rl_once (Links K) e o ∧
    (∀ x z, ¬ Origin (Links K) x →
      (sx_next (Links K) (sx_quiet (Links K) x) z ↔ Aligned (Links K) x z)) ∧
    ¬ sx_datum (Links K) ∧
    (∀ v x y, polar_code_eq (P (B v x) y) (P x (B v y)) ∧
      polar_code_eq (P (C v x) y) (polar_code_neg p (P x (C v y))) ∧
      polar_code_eq (N (B v x) y) (polar_code_neg p (N x (B v y))) ∧
      polar_code_eq (N (C v x) y) (N x (C v y))) ∧
    (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
    (¬ ∃ d, ordered_products p d) ∧ ¬ ∃ a, ordered_phase p a := by
  obtain ⟨X,K,e,f,o,r,h,one,no,extra⟩ := br_signs_without_products
  obtain ⟨g,ret,_⟩ := sx_one_step.mpr (br_plain.mp ⟨f,h,one⟩)
  exact ⟨X,K,e,f,o,r,g,ret,one,(sx_period g one).mp ret,fun q => no (sx_binary.mp q),extra⟩

theorem sx_skew :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
    sx_env (Links K) e o ∧ sx_return (Links K) e ∧ rl_once (Links K) e o ∧
    (∀ x z, ¬ Origin (Links K) x →
      (sx_next (Links K) (sx_quiet (Links K) x) z ↔ Aligned (Links K) x z)) ∧
    ¬ sx_datum (Links K) ∧
    (∃ d, ordered_products r.spine d) ∧
    (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
    ∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w := by
  obtain ⟨X,K,e,f,o,r,h,one,no,extra⟩ := br_products_without_heat
  obtain ⟨g,ret,_⟩ := sx_one_step.mpr (br_plain.mp ⟨f,h,one⟩)
  exact ⟨X,K,e,f,o,r,g,ret,one,(sx_period g one).mp ret,fun q => no (sx_binary.mp q),extra⟩

#print axioms sx_real
#print axioms sx_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
