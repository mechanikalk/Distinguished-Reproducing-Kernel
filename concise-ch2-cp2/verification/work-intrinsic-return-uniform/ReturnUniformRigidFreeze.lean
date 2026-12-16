import ReturnUniformRigidShift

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


variable {P R U V A B T : X → X → Prop}

/-- A stationary row in the failure branch has just one name.
    Every shift on the same marks fixes exactly that name. -/
theorem uf_rigid_freeze (g : gr_base Q e o M) (ra : Radial Q e a) (aa : M a a)
    (s : ex_shift Q e o N) :
    N a a ∧ ∀ x y, N x y → (SameRow Q x y ↔ x=a ∧ y=a) := by
  have m := g.2.1
  have live := ex_live_e g.1 m
  have sep : ¬ SameRow Q o e := fun t => live (fun k h => (gr_origin g).1 k ((t k).mpr h))
  have nonzero : a ≠ o := by
    intro eq
    subst a
    exact sep (gr_outputs g.1 m.1 aa m.2.1)
  have pin := ((ge_target live g.2.2.1 ra).resolve_left nonzero).2
  obtain ⟨b,ab⟩ := s.1.total a
  have ax : N a a := pin _ (uf_rigid_shift g s aa ab) ▸ ab
  refine ⟨ax,?_⟩
  intro x y xy
  constructor
  · intro row
    have h := uf_rigid_fixed g s.1 s.2.1 sep ax (fun _ => Iff.rfl) xy row
    exact ⟨pin _ h,pin _ (fun t => (h t).trans (row t))⟩
  rintro ⟨rfl,rfl⟩
  exact fun _ => Iff.rfl

/-- For fixed marks the growth alternative is intrinsic. Either all
    displacements progress or the same unique point stops in all of them. -/
theorem uf_rigid_stop_or_grow (g : gr_base Q e o M) :
    (∃ a, Radial Q e a ∧ ∀ N, ex_shift Q e o N →
      N a a ∧ ∀ x y, N x y → (SameRow Q x y ↔ x=a ∧ y=a)) ∨
    (∀ N, ex_shift Q e o N → gr_return Q e o N) := by
  rcases gr_alternative g with ⟨a,ra,aa⟩|h
  · exact .inl ⟨a,ra,fun _ => uf_rigid_freeze g ra aa⟩
  right
  intro N s
  refine ⟨⟨g.1,s,g.2.2⟩,?_⟩
  intro x _
  obtain ⟨y,xy⟩ := s.1.total x
  obtain ⟨z,xz⟩ := g.2.1.1.total x
  exact ⟨_,xy,fun row => ex_free h xz (fun t =>
    (row t).trans (uf_rigid_shift g s xz xy t).symm)⟩

#print axioms uf_rigid_freeze
#print axioms uf_rigid_stop_or_grow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
