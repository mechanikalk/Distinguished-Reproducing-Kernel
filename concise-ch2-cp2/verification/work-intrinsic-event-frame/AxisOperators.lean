import AxisGrow
import AxisSelect

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


/-- Each diagonal value has an actual self-adjoint operator square root.
    The same exchange family also contains a comparison-preserving skew
    operator of order four on rows. Both witnesses come from the unit. -/
theorem growth_operators (law : ReturnsAt K e f o)
    (grow : ∀ S : X → Prop, Release.Batch S → (∃ y, S y) →
      (∀ y, S y → ∃ D, Corresponds D K K ∧ Transport K D ∧ D f y) →
      ∃ M x y, Corresponds M K K ∧ Transport K M ∧ M f x ∧ M x y ∧ S y ∧
        ∀ w, S w → ¬ SameRow (Links K) x w) :
    let Q := Links K
    let T := TurnExchange Q e f
    (∀ x d, K x x d → ∃ u t, K u e t ∧ K e u t ∧
      (∀ a, ∃ b, T t a b) ∧
      (∀ a b c h r, T t a b → T t c h →
        (Projective.pairing Q e b c r ↔ Projective.pairing Q e a h r)) ∧
      ∀ a c, (∃ b, T t a b ∧ T t b c) ↔ ProjectiveScale Q e d a c) ∧
    ∃ z i j, K z e i ∧ K e z j ∧ K i j o ∧ i ≠ j ∧
      (∀ a, ∃ b, T i a b) ∧
      (∀ a b c h r, T i a b → T i c h → (K a c r ↔ K b h r)) ∧
      (∀ a b c h r s, T i a b → T i c h → Projective.pairing Q e b c r →
        Projective.pairing Q e a h s → Plus Q e f r s o) ∧
      ∀ a c, ((∃ b, T i a b ∧ T i b c) ↔ IntrinsicSum Q a c o) ∧
        ((∃ b h k, T i a b ∧ T i b h ∧ T i h k ∧ T i k c) ↔ SameRow Q a c) := by
  intro Q T
  obtain ⟨roots,i,j,orth⟩ := (steps_selection law).mp ((growth_iff law).mp grow)
  have sym := (ScriptLimit.column_iff law).mpr roots
  have polar := (Cycle.output_iff law).mp orth
  have ne := (Cycle.orientations law orth).1
  obtain ⟨z,zi,zj,ij⟩ := (Cycle.loop_iff law).mpr polar
  constructor
  · intro x d k
    obtain ⟨u,t,_,ut,tu,tt,de⟩ := sym x d k
    obtain ⟨total,_,adj⟩ := (ScriptLimit.transpose_iff law ut t).mp tu
    have sq := ScriptLimit.diagonal_read law (Temperature.diagonal law k).1 (Cycle.flip law ut tu) tt de
    exact ⟨u,t,ut,tu,total,adj,ScriptLimit.turn_mul law sq⟩
  obtain ⟨total,keep,skew⟩ := (ScriptLimit.column_operator law i).mp ⟨j,z,zi,zj,ij⟩
  have test := (Cycle.output_iff law).mpr polar
  exact ⟨z,i,j,zi,zj,ij,ne,total,keep,skew,fun _ _ =>
    ⟨exchange_twice law test,exchange_four law test⟩⟩

#print axioms growth_operators
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
