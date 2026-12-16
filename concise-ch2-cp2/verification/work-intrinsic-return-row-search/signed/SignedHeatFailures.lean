import SignedRevisitReturn
import ClosureLimits
import HistoryReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Every nonempty finite state admits a strict next stage, even on
    the examples below. The new output is fresh up to equality of rows. -/
theorem hs_strict_stage (r : ReturnsAt K e f o) {S : X → Prop}
    (fin : Batch S) (live : ∃ x, S x) :
    Batch (Growth.Step K S) ∧
    (∀ x y z, S x → S y → S z →
      (Growth.Seen K (Growth.Step K S) x y z ↔ Growth.Seen K S x y z)) ∧
    ∃ x y, S x ∧ Growth.Seen K (Growth.Step K S) x x y ∧
      ∀ w, S w → ¬ SameRow (Links K) y w := by
  have ag : Agree K K := fun _ _ _ => Iff.rfl
  obtain ⟨ft,old,x,y,z,sx,_,xy,_,yy,miss⟩ := Release.finite_return r ag fin live
  refine ⟨ft,old,x,y,sx,xy,?_⟩
  intro w sw row
  exact miss w sw ((r.rows.2.2 row row z).mp yy)

/-- Expansion and responses everywhere can coexist with failure of
    the operator law and failure to reconstruct the signed pair. -/
theorem hs_heat_real_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Expands K K ∧ History.Continues K e f o ∧ joint_bound K e f o ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (¬ ∃ d, ordered_products r.spine d) ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧
      ¬ rax_solution (Links K) e K (hs_dual K) := by
  obtain ⟨X,K,e,f,o,r,expand,bound,heat,single,_,no⟩ := cl_real
  have fails : ¬ hs_axis_closure (Links K) e := fun h => no ((hs_heat_full r).mp h)
  exact ⟨X,K,e,f,o,r,expand,History.persistence r,bound,heat,
    fun p => fails ((hs_heat_products r).mpr ⟨p,heat⟩),single,
    fun pair => fails ((hs_heat_pair r).mpr pair)⟩

/-- Products in both orders, the sharp decay threshold and all integer
    responses still allow the first fractional response to fail. -/
theorem hs_heat_skew_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Expands K K ∧ History.Continues K e f o ∧ joint_bound K e f o ∧
      (∃ d, ordered_products r.spine d) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ x n, ∃ w, Temperature.Response K e f x (n+2) 1 w) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧
      ¬ rax_solution (Links K) e K (hs_dual K) := by
  obtain ⟨X,K,e,f,o,r,expand,bound,prod,_,dec,whole,gap,single,_⟩ := cl_skew
  have miss : ∀ w, ¬ Temperature.Response K e f e 3 2 w := gap 1 1
  refine ⟨X,K,e,f,o,r,expand,History.persistence r,bound,prod,dec,whole,miss,single,?_⟩
  intro pair
  obtain ⟨w,ok⟩ := ((hs_heat_products r).mp ((hs_heat_pair r).mpr pair)).2 e
  exact miss w ok

#print axioms hs_strict_stage
#print axioms hs_heat_real_gap
#print axioms hs_heat_skew_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
