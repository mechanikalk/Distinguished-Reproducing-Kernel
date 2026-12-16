import RelationalOperators
import RelationalTwo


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

theorem rl_singleton :
    let K := fun (_ _ _ : Unit) => True
    (∀ x, ob_occurs K x) ∧ Agree K (JointRead K () () ()) ∧
      rl_rule (Links K) () () () ∧ K () () () ∧ ¬ cl_datum K := by
  intro K
  obtain ⟨g,_,_,_,_,fail⟩ := se_singleton
  have same (x y u v : Unit) : SameProbes (Links K) x y u v := by
    cases x; cases y; cases u; cases v
    exact fun _ _ => Iff.rfl
  refine ⟨fun _ => ⟨(),(),.inl True.intro⟩,OrbitEquation.read g,⟨?_,?_⟩,True.intro,fail⟩
  · rintro ⟨⟩ _
    exact .inl rfl
  intro x _
  refine ⟨(),(),?_⟩
  intro y _
  refine ⟨⟨(),same _ _ _ _,same _ _ _ _,?_⟩,?_⟩
  · intro w _ _ _
    cases w; cases y
    exact fun _ => Iff.rfl
  intro z _
  exact ⟨(),(),same _ _ _ _,same _ _ _ _,same _ _ _ _,same _ _ _ _,same _ _ _ _,fun _ => ⟨(),.inl rfl,fun _ => Iff.rfl⟩⟩

theorem rl_failure (r : ReturnsAt K e f o) (gap : ¬ st_input K) :
    (∀ x, ob_occurs K x) ∧ Agree K (JointRead K e f o) ∧ ¬ K e e e ∧
      rl_patch (Links K) e f ∧ rl_once (Links K) e o ∧ ¬ rl_round (Links K) e o ∧ ¬ rl_input K := by
  have no : ¬ rl_input K := fun h => gap (st_exact.mpr (rl_iff.mpr ⟨ob_all r,h⟩))
  exact ⟨ob_all r,r.read,ob_missed r,rl_patch_of r,rl_once_of r,
    fun q => no ⟨e,f,o,r.read,ob_missed r,q,rl_patch_of r⟩,no⟩

theorem rl_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      (∀ x, ob_occurs K x) ∧ Agree K (JointRead K e f o) ∧ ¬ K e e e ∧
      rl_patch (Links K) e f ∧ rl_once (Links K) e o ∧ ¬ rl_round (Links K) e o ∧ ¬ rl_input K ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ (S : X → Prop) (n : Nat), Batch S → (∃ x, S x) →
        ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → se_larger K (A k) (A (k+1))) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → ¬ st_turn K y v) := by
  obtain ⟨X,K,e,f,o,r,_,heat,_,grow,no,gap⟩ := st_real
  obtain ⟨a,b,c,d,u,h,j⟩ := rl_failure r gap
  exact ⟨X,K,e,f,o,a,b,c,d,u,h,j,heat,grow,no⟩

theorem rl_skew :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      (∀ x, ob_occurs K x) ∧ Agree K (JointRead K e f o) ∧ ¬ K e e e ∧
      rl_patch (Links K) e f ∧ rl_once (Links K) e o ∧ ¬ rl_round (Links K) e o ∧ ¬ rl_input K ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → st_turn K y v ∧ ¬ st_test K y v) := by
  obtain ⟨X,K,e,f,o,r,_,dec,fail,turn,gap⟩ := st_skew
  obtain ⟨a,b,c,d,u,h,j⟩ := rl_failure r gap
  exact ⟨X,K,e,f,o,a,b,c,d,u,h,j,dec,fail,turn⟩

#print axioms rl_singleton
#print axioms rl_failure
#print axioms rl_real
#print axioms rl_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
