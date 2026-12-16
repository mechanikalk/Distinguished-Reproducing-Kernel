import SymmetryCoreDuplicate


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
theorem sc_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    let B := ordered_boost p
    let C := ordered_compact p
    sc_base (Links K) e o ∧ sc_separate (Links K) e o ∧
    (∀ x z, ¬ Origin (Links K) x →
      (sx_next (Links K) (sx_quiet (Links K) x) z ↔ Aligned (Links K) x z)) ∧
    ¬ sc_datum (Links K) ∧
    (∀ v x y, polar_code_eq (P (B v x) y) (P x (B v y)) ∧
      polar_code_eq (P (C v x) y) (polar_code_neg p (P x (C v y))) ∧
      polar_code_eq (N (B v x) y) (polar_code_neg p (N x (B v y))) ∧
      polar_code_eq (N (C v x) y) (N x (C v y))) ∧
    (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
    (¬ ∃ d, ordered_products p d) ∧ ¬ ∃ a, ordered_phase p a := by
  obtain ⟨X,K,e,f,o,r,h,one,no,extra⟩ := br_signs_without_products
  obtain ⟨i,st⟩ := br_plain.mp ⟨f,h,one⟩
  obtain ⟨g,sep⟩ := sc_plain.mpr ⟨i,st⟩
  exact ⟨X,K,e,f,o,r,g,sep,sn_cycle st,fun q => no (sx_binary.mp (sc_previous.mp q)),extra⟩

theorem sc_skew :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
    sc_base (Links K) e o ∧ sc_separate (Links K) e o ∧
    (∀ x z, ¬ Origin (Links K) x →
      (sx_next (Links K) (sx_quiet (Links K) x) z ↔ Aligned (Links K) x z)) ∧
    ¬ sc_datum (Links K) ∧
    (∃ d, ordered_products r.spine d) ∧
    (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
    ∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w := by
  obtain ⟨X,K,e,f,o,r,h,one,no,extra⟩ := br_products_without_heat
  obtain ⟨i,st⟩ := br_plain.mp ⟨f,h,one⟩
  obtain ⟨g,sep⟩ := sc_plain.mpr ⟨i,st⟩
  exact ⟨X,K,e,f,o,r,g,sep,sn_cycle st,fun q => no (sx_binary.mp (sc_previous.mp q)),extra⟩

#print axioms sc_real
#print axioms sc_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
