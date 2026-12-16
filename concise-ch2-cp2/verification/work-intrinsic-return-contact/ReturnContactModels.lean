import ReturnContactBalance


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

/-- The constructed real chart has both individual signs, the
    thermal responses and no joint trace with two live displacements. -/
theorem ct_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let p := r.spine
      let z := polar_code_zero p
      let v := (polar_code_one (Links K) e,z)
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ s : Bool, ∃ A, (∀ x, ∃ a, A x a) ∧ ct_samples p A v s (!s) ∧
        ct_samples p (fun x a => A (mi_reflect p x) a) v (!s) s) ∧
      ¬ ct_pair p ∧ ¬ ct_input (Links K) e o := by
  obtain ⟨X,K,e,f,o,r,_,_,_,_,heat,no,_⟩ := ex_real
  have bad : ¬ ct_pair r.spine := fun h => no ((ct_quarter r).mp h)
  refine ⟨X,K,e,f,o,r,heat,?_,bad,fun h => bad ((ct_balance r).mp h).2⟩
  intro s
  obtain ⟨A,t,u,v,_⟩ := (ct_present r).2 s
  exact ⟨A,t,u,v⟩

/-- Even the product trace and strict expansion can coexist with
    a missing thermal response. -/
theorem ct_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      ct_pair r.spine ∧ Expands K K ∧ History.Continues K e f o ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧ ¬ ct_input (Links K) e o := by
  obtain ⟨X,K,e,f,o,r,_,_,ex,hist,_,q,_,miss,_⟩ := ex_gap
  refine ⟨X,K,e,f,o,r,(ct_quarter r).mpr q,ex,hist,miss,?_⟩
  intro h
  obtain ⟨w,a⟩ := ((ct_balance r).mp h).1 e
  exact miss w a

#print axioms ct_real
#print axioms ct_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
