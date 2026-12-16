import ReturnUniformCriterion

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



variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}

/-- Pull a diagonal test back through a correspondence without choosing
    a name for any row. The test need only be defined consistently on
    the specified subset, which need not contain whole rows. -/
theorem uf_size_anti (num : ∃ put : Nat → X, ∀ x, ∃ n, put n=x)
    (g : Bridge Q R G) (S : Y → Prop) (read : Y → Nat → Prop)
    (stable : ∀ u v, S u → S v → SameRow R u v → ∀ n, read u n ↔ read v n) :
    ∃ P : Nat → Prop, ∀ y, S y → ∃ n, P n ↔ ¬ read y n := by
  obtain ⟨put,onto⟩ := num
  refine ⟨fun n => ¬ ∃ v, G (put n) v ∧ S v ∧ read v n,?_⟩
  intro y sy
  obtain ⟨x,xy⟩ := g.right y
  obtain ⟨n,rfl⟩ := onto x
  exact ⟨n,fun off hit => off ⟨y,xy,sy,hit⟩,fun off ⟨v,xv,sv,hit⟩ =>
    off ((stable v y sv sy (g.same_row xv xy) n).mp hit)⟩

theorem uf_size_omit (num : ∃ put : Nat → X, ∀ x, ∃ n, put n=x)
    (g : Bridge Q R G) (S : Y → Prop) (read : Y → Nat → Prop)
    (stable : ∀ u v, S u → S v → SameRow R u v → ∀ n, read u n ↔ read v n) :
    ¬ ∀ P : Nat → Prop, ∃ y, S y ∧ ∀ n, read y n ↔ P n := by
  obtain ⟨P,anti⟩ := uf_size_anti num g S read stable
  intro full
  obtain ⟨y,sy,all⟩ := full P
  obtain ⟨n,t⟩ := anti y sy
  have bad := (all n).trans t
  have off := fun h => bad.mp h h
  exact off (bad.mpr off)

/-- Even a relational encoding of all predicates is impossible when
    its values on a single row agree pointwise. No decoder is required. -/
theorem uf_size_rows (num : ∃ put : Nat → X, ∀ x, ∃ n, put n=x)
    (g : Bridge Q R G) (code : (Nat → Prop) → Y → Prop)
    (unique : ∀ P T u v, code P u → code T v → SameRow R u v → ∀ i, P i ↔ T i) :
    ¬ ∀ P, ∃ y, code P y := by
  let read := fun y i => ∃ P, code P y ∧ P i
  have test {P : Nat → Prop} {y : Y} (py : code P y) (i : Nat) : read y i ↔ P i :=
    ⟨fun ⟨T,ty,ti⟩ => (unique T P y y ty py (fun _ => Iff.rfl) i).mp ti,
      fun pi => ⟨P,py,pi⟩⟩
  intro full
  apply uf_size_omit num g (fun y => ∃ P, code P y) read
  · rintro u v ⟨P,pu⟩ ⟨T,tv⟩ row i
    exact (test pu i).trans ((unique P T u v pu tv row i).trans (test tv i).symm)
  intro P
  obtain ⟨y,py⟩ := full P
  exact ⟨y,⟨P,py⟩,test py⟩

/-- A closed countable solution. No incidence correspondence to any
    target can cover even a subset with all the indicated readings. -/
theorem uf_size_closed :
    ∃ (X : Type) (Q : X → X → Prop),
      uf_datum Q ∧ (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (S : Y → Prop) (read : Y → Nat → Prop),
        (∀ u v, S u → S v → SameRow R u v → ∀ n, read u n ↔ read v n) →
        (∀ P : Nat → Prop, ∃ y, S y ∧ ∀ n, read y n ↔ P n) →
        ¬ ∃ G, Bridge Q R G := by
  obtain ⟨X,Q,e,o,_,M,_,_,num,h,_⟩ := gr_opposite
  refine ⟨X,Q,uf_return.mpr ⟨e,o,M,h⟩,num,?_⟩
  rintro Y R S read stable full ⟨G,g⟩
  exact uf_size_omit num g S read stable full

#print axioms uf_size_anti
#print axioms uf_size_omit
#print axioms uf_size_rows
#print axioms uf_size_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
