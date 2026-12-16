import ObservedRepeat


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

/-- All the positive comparisons, even together, allow the table
    with only one answer. This also witnesses positive occurrence. -/
theorem ob_singleton :
    let K := fun (_ _ _ : Unit) => True
    (∀ x, ob_occurs K x) ∧ (∃ e f o, ob_local K e f o) ∧
      (∃ z, ob_flat K z) ∧ ¬ cl_datum K := by
  intro K
  obtain ⟨g,rep,_,_,_,bad⟩ := se_singleton
  refine ⟨fun _ => ⟨(),(),.inl True.intro⟩,⟨(),(),(),g,rep,?_,?_⟩,
    ⟨(),fun _ _ _ _ => True.intro⟩,bad⟩
  · intro x _
    cases x
    exact .inl rfl
  intro x _
  cases x
  refine ⟨(),(),(pair_self K ()).aligned,?_⟩
  intro u _
  have id (a : Unit) : on_match K () () () () a a :=
    ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  exact ⟨⟨u,id u⟩,fun z => ⟨u,z,id u,id z,Iff.rfl⟩⟩

theorem ob_failure (r : ReturnsAt K e f o) (gap : ¬ st_input K) :
    (∀ x, ob_occurs K x) ∧ (¬ ∃ z, ob_flat K z) ∧ ob_plain K e f o ∧
      ¬ ∃ a b c, ob_local K a b c :=
  ⟨ob_all r,ob_contrast r,ob_plain_of r,
    fun h => gap (st_exact.mpr (ob_full.mpr ⟨ob_all r,ob_contrast r,h⟩))⟩

/-- The real example grows and supplies every 3/2 response.
    No choice of marks makes the four tests simultaneous. -/
theorem ob_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      (∀ x, ob_occurs K x) ∧ (¬ ∃ z, ob_flat K z) ∧ ob_plain K e f o ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ (S : X → Prop) (n : Nat), Batch S → (∃ x, S x) →
        ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → se_larger K (A k) (A (k+1))) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → ¬ st_turn K y v) ∧ ¬ ∃ a b c, ob_local K a b c := by
  obtain ⟨X,K,e,f,o,r,_,heat,_,grow,no,gap⟩ := st_real
  obtain ⟨occ,sep,plain,fail⟩ := ob_failure r gap
  exact ⟨X,K,e,f,o,occ,sep,plain,heat,grow,no,fail⟩

/-- A second example supplies the reversal and the decay order.
    It fails every odd/even response at the unit. -/
theorem ob_skew :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      (∀ x, ob_occurs K x) ∧ (¬ ∃ z, ob_flat K z) ∧ ob_plain K e f o ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → st_turn K y v) ∧ ¬ ∃ a b c, ob_local K a b c := by
  obtain ⟨X,K,e,f,o,r,_,dec,fail,rev,gap⟩ := st_skew
  obtain ⟨occ,sep,plain,no⟩ := ob_failure r gap
  exact ⟨X,K,e,f,o,occ,sep,plain,dec,fail,fun _ _ ny sv fr => (rev _ _ ny sv fr).1,no⟩

#print axioms ob_singleton
#print axioms ob_failure
#print axioms ob_real
#print axioms ob_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
