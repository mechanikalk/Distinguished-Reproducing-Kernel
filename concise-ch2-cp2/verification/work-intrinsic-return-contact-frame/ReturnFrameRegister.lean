import ReturnFrameRecord

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Instantiate the original proof term on both faces of every
solution. Each depth is arbitrary and the recorded proposition retains
the entire original signature, including all its binders. -/
theorem cf_register (P : Prop) (proof : P) :
    ∀ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      rf_solution Q e K L → ∀ n m, fold_record K n (fold_record L m P) := by
  intro X Q e K L s n m
  exact (cf_membership Q P n m).1.mpr (fun _ => proof) e K L s

/-- Universal recording over all solutions is nonvacuous. The backward
implication uses the constructed solution and reads both layers. -/
theorem cf_global (P : Prop) (n m : Nat) :
    (∀ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      rf_solution Q e K L → fold_record K n (fold_record L m P)) ↔ P := by
  constructor
  · intro every
    obtain ⟨X,Q,e,K,L,_,s,_⟩ := cf_inhabited
    exact fold_read m _ (fold_read n _ (every X Q e K L s))
  exact fun proof X Q e K L s => cf_register P proof X Q e K L s n m

/-- There is one witness common to all proved propositions and all
pairs of depths. Its construction has no proof argument. -/
theorem cf_one_solution :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      cf_datum Q ∧ rf_solution Q e K L ∧
      ∀ (P : Prop) n m, fold_record K n (fold_record L m P) ↔ P := by
  obtain ⟨X,Q,e,K,L,d,s,_⟩ := cf_inhabited
  exact ⟨X,Q,e,K,L,d,s,fun P n m =>
    ⟨fun v => fold_read m _ (fold_read n _ v),fun p => cf_register P p X Q e K L s n m⟩⟩

#print axioms cf_register
#print axioms cf_global
#print axioms cf_one_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
