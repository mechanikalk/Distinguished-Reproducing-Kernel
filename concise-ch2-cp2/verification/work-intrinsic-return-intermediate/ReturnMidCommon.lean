import ReturnMidCentral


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

variable {R S T U V : X → X → Prop}


/-- A reversal-insensitive observation is invariant under a common
    motion of the two arguments. -/
def mi_common (Q : X → X → Prop) :=
  ∀ S, ro_blind Q S → ∀ M, sc_pair Q M M → ∀ x y, M x y → S x → S y

/-- A finite extension condition follows from pure invariance.
    The proof also recovers factorization of every central motion. -/
theorem mi_common_iff (r : ReturnsAt K e f o) :
    mi_common (Links K) ↔ ∃ x, mi_grow (Links K) x := by
  constructor
  · intro common
    refine ⟨e,(mi_grow_iff r).mpr ((ordered_grows_iff r r.spine.unit).mpr ?_)⟩
    apply (ordered_central_steps r).mpr
    intro a unit
    obtain ⟨p,_,ab,_⟩ := geometry r
    have m := (mi_central r).mpr (ordered_central_scale r unit)
    obtain ⟨b,bb⟩ := common _ (ro_detect p ab) _ m e a
      (ordered_central_mark p (show Radial (Links K) e a from by
        obtain ⟨_,adj,_⟩ := unit
        exact adj.radial)) ⟨_,p.unit_left (.inl rfl)⟩
    exact ⟨b,script_sign_unit_root p ab bb unit,bb⟩
  rintro ⟨x,h⟩ S s D m y z yz sy
  have g := (mi_grow_iff r).mp h
  obtain ⟨T,t,steps⟩ := ordered_grows_steps r (ordered_grows_live r g) g D ((mi_central r).mp m)
  obtain ⟨w,yw,wz⟩ := steps _ _ yz
  exact ro_shift s ((mi_central r).mpr t) yw wz sy

theorem mi_common_two (r : ReturnsAt K e f o) :
    ro_law (Links K) ↔ mi_common (Links K) ∧ mi_two (Links K) :=
  (mi_joint r).trans (and_congr (mi_common_iff r).symm Iff.rfl)

theorem mi_common_steps (r : ReturnsAt K e f o) :
    mi_common (Links K) ↔
      ∀ M, sc_pair (Links K) M M → ∃ T, sc_pair (Links K) T T ∧
        ∀ x y, M x y → ∃ z, T x z ∧ T z y := by
  constructor
  · intro h M m
    obtain ⟨x,g⟩ := (mi_common_iff r).mp h
    have grow := (mi_grow_iff r).mp g
    obtain ⟨T,t,steps⟩ := (ordered_grows_iff r (ordered_grows_live r grow)).mp grow M
      ((mi_central r).mp m)
    exact ⟨T,(mi_central r).mpr t,steps⟩
  intro h S s M m x y xy sx
  obtain ⟨T,t,step⟩ := h _ m
  obtain ⟨z,xz,zy⟩ := step _ _ xy
  exact ro_shift s t xz zy sx

#print axioms mi_common
#print axioms mi_common_iff
#print axioms mi_common_two
#print axioms mi_common_steps
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
