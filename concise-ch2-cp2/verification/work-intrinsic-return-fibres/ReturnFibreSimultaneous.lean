import ReturnFibreBatch
import ReturnFibreJoint
import ReturnFibreQuad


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

/-- One finite successor can handle every old live point simultaneously.
    The previous comparison step, including all of its labels, is retained. -/
theorem fr_next_iff (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔
      ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, fr_next K e f o S T := by
  refine ⟨fun h _ fs live => fr_batch r ((ca_datum r).mp h) fs live,?_⟩
  intro step
  apply (fr_grow r).mpr
  intro x nx S fs
  obtain ⟨_,_,_,F,cover,valid,_⟩ := step _ (Release.insert x fs) ⟨x,.inr rfl⟩
  obtain ⟨y,xy⟩ := cover x (.inr rfl) nx
  obtain ⟨_,_,_,best,fresh⟩ := valid x y xy
  exact ⟨y,best,fun z sz => fresh z (.inl (.inl sz))⟩

/-- Equivalent descriptions of the datum by simultaneous optimal renewal
    and by the compact quadrances of two successive comparisons. -/
theorem fr_quadrance (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔ ∀ x, x≠o → ∀ S : X → Prop, Batch S →
      ∃ y, fr_peak K e f o x y ∧ ∀ z, S z → ¬ SameRow (Links K) y z := by
  apply (fr_grow r).trans
  apply forall_congr'
  intro x
  refine imp_congr Iff.rfl (forall_congr' fun _ => imp_congr Iff.rfl ?_)
  exact exists_congr fun _ => and_congr (fr_peak_iff r).symm Iff.rfl

/-- Extra size at the unit alone is sufficient. This test has no
    explicit thermal parameter, distinguished phase or comparison label. -/
theorem fr_local (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔ ∀ x, x≠o → ∀ a b, ∃ y, fr_peak K e f o x y ∧ y≠a ∧ y≠b := by
  constructor
  · intro h x nx a b
    obtain ⟨y,g,fresh⟩ := (fr_quadrance r).mp h x nx _ (Release.insert b (Release.single a))
    exact ⟨y,g,fun eq => fresh y (.inl eq) (fun _ => Iff.rfl),
      fun eq => fresh y (.inr eq) (fun _ => Iff.rfl)⟩
  intro all
  apply (fr_joint r).mpr
  constructor
  · intro x nx
    obtain ⟨y,g,_⟩ := all x nx o o
    exact ⟨y,(fr_peak_iff r).mp g⟩
  have ne : e≠o := fun he => r.spine.unit (he.symm ▸ r.spine.origin)
  obtain ⟨x,hx,_⟩ := all e ne o o
  obtain ⟨y,hy,yx,_⟩ := all e ne x x
  obtain ⟨z,hz,zx,zy⟩ := all e ne x y
  exact ⟨x,y,z,(fr_peak_iff r).mp hx,(fr_peak_iff r).mp hy,(fr_peak_iff r).mp hz,
    Ne.symm yx,Ne.symm zy,zx⟩

#print axioms fr_next_iff
#print axioms fr_quadrance
#print axioms fr_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
