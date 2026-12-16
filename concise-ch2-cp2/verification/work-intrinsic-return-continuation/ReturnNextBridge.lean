import ReturnNextRun
import ReturnNextFinite
import ReturnNextCubicEntry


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

variable {L : X → X → X → Prop} {S T U V : X → Prop}
variable {put : Nat → X} {C : Nat → X × X → X}

theorem nx_partner (r : ReturnsAt K e f o) :
    Partners K (Dual (Links K) e false) e f o := by
  obtain ⟨p,a,c,k⟩ := geometry r
  exact regenerate p a c k (fun _ _ _ => Iff.rfl)

theorem nx_marked (du : Partners K L e f o) :
    nx_return K L ↔ cl_datum K := by
  have whole := datum_full du.1
  exact (nx_full du).trans ⟨fun h => cl_exact.mpr ⟨whole,h⟩,fun d => (cl_exact.mp d).2⟩

theorem nx_exact :
    cl_datum K ↔ ∃ L e f o, Partners K L e f o ∧ nx_return K L := by
  constructor
  · intro d
    obtain ⟨_,_,_,r⟩ := comparison_one.mp d.1
    exact ⟨_,_,_,_,nx_partner r,(nx_marked (nx_partner r)).mpr d⟩
  rintro ⟨_,_,_,_,du,h⟩
  exact (nx_marked du).mp h

/-- The dual test and the repeated single-column reading are
    equivalent on the same chart. -/
theorem nx_repeat (du : Partners K L e f o) :
    nx_return K L ↔ nx_cubic_repeat K e :=
  (nx_full du).trans (nx_cubic_repeat_iff (datum_returns_at du.1)).symm

/-- Existence of a next state transfers from the unbounded
    comparison rule to finite strict extensions with a bound. -/
theorem nx_local (du : Partners K L e f o) :
    nx_return K L ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, nx_stage K L S T := by
  refine ⟨?_,nx_four⟩
  intro h S fs live
  obtain ⟨T,_,g⟩ := nx_extend du h fs live
  exact ⟨T,g⟩

theorem nx_strengthen (du : Partners K L e f o)
    (grow : ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, nx_stage K L S T) :
    (∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T ∧ nx_stage K L S T) ∧
    (∃ D, ordered_products (datum_returns_at du.1).spine D) ∧
    ∀ x, ∃ w, Temperature.Response K e f x 3 2 w := by
  have h := nx_four grow
  exact ⟨fun _ => nx_extend du h,sy_expand (datum_returns_at du.1)
    (sy_exact.mp ((nx_marked du).mp h)).2⟩

/-- A single exhaustive history is sufficient. For the opposite
    implication a countable presentation constructs one history
    that is finite at each step. -/
theorem nx_exhaust (du : Partners K L e f o) (idx : X → Nat) (back : ∀ x, put (idx x)=x) :
    nx_return K L ↔ ∃ A : Nat → X → Prop, (∀ x, ∃ n, A n x) ∧
      ∀ n, Batch (A n) ∧ nx_stage K L (A n) (A (n+1)) := by
  constructor
  · intro h
    obtain ⟨A,_,cover,grow⟩ := nx_run du h idx back (Release.single e) ⟨_,rfl⟩
    exact ⟨A,cover,fun n => ⟨(grow n).1,(grow n).2.2⟩⟩
  rintro ⟨A,cover,grow⟩
  exact nx_from_history A cover fun n => (grow n).2

#print axioms nx_partner
#print axioms nx_marked
#print axioms nx_exact
#print axioms nx_repeat
#print axioms nx_local
#print axioms nx_strengthen
#print axioms nx_exhaust
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
