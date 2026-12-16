import ReturnResidualBalance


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

/-- Both signs separately and all thermal responses can hold while
    every attempted two-step meeting misses its initial point. -/
theorem rs_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let p := r.spine
      let z := polar_code_zero p
      let v := (polar_code_one (Links K) e,z)
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ s : Bool, ∃ A, (∀ x, ∃ a, A x a) ∧ ct_samples p A v s (!s) ∧
        ct_samples p (fun x a => A (mi_reflect p x) a) v (!s) s) ∧
      ¬ (∃ M N D x z b t y, sc_pair (Links K) M N ∧ sc_pair (Links K) D D ∧
      M x z ∧ N b z ∧ D b t ∧ D t y ∧ Links K y x) ∧ ¬ rs_two (Links K) e o := by
  obtain ⟨X,K,e,f,o,r,heat,both,bad,_⟩ := ct_real
  exact ⟨X,K,e,f,o,r,heat,both,fun l => bad ((rs_meeting r).mp l),
    fun h => bad ((rs_balance r).mp h).2⟩

/-- Conversely, the meeting, expansion and a continuing history
    can coexist with failure of the response at e. -/
theorem rs_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (_r : ReturnsAt K e f o),
      (∃ M N D x z b t y, sc_pair (Links K) M N ∧ sc_pair (Links K) D D ∧
      M x z ∧ N b z ∧ D b t ∧ D t y ∧ Links K y x) ∧
      Expands K K ∧ History.Continues K e f o ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧ ¬ rs_two (Links K) e o := by
  obtain ⟨X,K,e,f,o,r,pair,ex,hist,miss,_⟩ := ct_gap
  exact ⟨X,K,e,f,o,r,(rs_meeting r).mpr pair,ex,hist,miss,fun h => by
    obtain ⟨w,a⟩ := ((rs_balance r).mp h).1 e
    exact miss w a⟩

#print axioms rs_real
#print axioms rs_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
