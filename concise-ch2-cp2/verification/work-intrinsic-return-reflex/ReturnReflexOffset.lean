import ReturnExposureSigned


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


variable {L : X → X → X → Prop}
variable {s n g : X}

/-- A change sends the empty row to w and preserves agreement
    on each live pencil. The reverse implication is unnecessary. -/
def rf_axis (Q M : X → X → Prop) (w : X) :=
  (∀ x, ∃ u, M x u) ∧ (∀ {x u}, Origin Q x → M x u → SameRow Q w u) ∧
  ∀ {k x y u v}, ¬ Origin Q k → Same Q k x y → M x u → M y v → Same Q k u v

theorem rf_offset (p : Spine Q e f o) (h : rf_axis Q M w) (mx : M x u) :
    ev_step Q w x u := by
  intro k quiet t rt
  rcases ev_origin p k with hk|nk
  · have hx : Origin Q x := fun i => quiet i (swap_radial (zero_axis hk))
    exact h.2.1 hx mx t
  obtain ⟨z,mz⟩ := h.1 o
  have same : Same Q k o x :=
    fun i ri => ⟨fun v => (p.origin i v).elim, fun v => (quiet i ri v).elim⟩
  exact (h.2.1 p.origin mz t).trans (h.2.2 nk same mz mx t rt)

/-- All displacements from w form a single dilation. A point on
    the actual radial line may have several names for its row. -/
theorem rf_affine (p : Spine Q e f o) (h : rf_axis Q M w) :
    ∃ a, Radial Q e a ∧ ∀ {x u}, M x u →
      ∃ v, ProjectiveScale Q e a x v ∧ IntrinsicSum Q w v u := by
  let D : X → X → Prop := fun x s => Radial Q x s ∧
    ∃ u v, M x u ∧ IntrinsicSum Q w v u ∧ SameRow Q s v
  have lift {x u} (mx : M x u) :
      ∃ s v, D x s ∧ SameRow Q s v ∧ IntrinsicSum Q w v u := by
    obtain ⟨_,v,⟨_,_,s,d,_,xs,sv⟩,sum⟩ := ev_along p (rf_offset p h mx)
    exact ⟨s,v,⟨d.ray xs,u,v,mx,sum,sv⟩,sv,sum⟩
  have dil : Dilation Q D := by
    refine ⟨?_,fun r => r.1,?_⟩
    · intro x
      obtain ⟨_,mx⟩ := h.1 x
      obtain ⟨s,_,ds,_⟩ := lift mx
      exact ⟨s,ds⟩
    rintro k x y s t nk xy ⟨_,u,v,mx,a,sv⟩ ⟨_,r,z,my,b,tz⟩ i ri
    have vz := (sum_laws p).reversible.back nk a b (h.2.2 nk xy mx my)
    exact (sv i).trans ((vz i ri).trans (tz i).symm)
  obtain ⟨a,da⟩ := dil.total e
  refine ⟨a,dil.ray da,?_⟩
  intro x u mx
  obtain ⟨s,v,ds,sv,sum⟩ := lift mx
  exact ⟨v,⟨dil.ray da,D,s,dil,da,ds,sv⟩,sum⟩

#print axioms rf_axis
#print axioms rf_offset
#print axioms rf_affine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
