import ReturnCutModels
import ReturnCutBall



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


/-- For every proposed decoding on an enumerated point carrier, a
    Boolean stream differs from its nth reading at the nth point. -/
theorem kc_omit (listing : ∃ put : Nat → X, ∀ x, ∃ n, put n=x)
    (read : X → Nat → Bool) :
    ∃ bits : Nat → Bool, ∀ x, ∃ n, read x n ≠ bits n := by
  obtain ⟨put,onto⟩ := listing
  refine ⟨fun n => !(read (put n) n),?_⟩
  intro x
  obtain ⟨n,rfl⟩ := onto x
  refine ⟨n,?_⟩
  have diff : ∀ b : Bool, b ≠ !b := by
    intro b
    cases b
    · exact fun bad => Bool.noConfusion bad
    · exact fun bad => Bool.noConfusion bad
  exact diff (read (put n) n)

/-- The full strong return has a model in which no single decoder on
    points covers all binary streams. This also covers any decoding that
    begins by reading the scalar axis as part of the point set. -/
theorem kc_small :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      kc_trial K L e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧ ir_datum (Links K) ∧
      kc_fresh K e f o ∧ (∀ x, x≠o → ∃ h, kc_cut K e f o x h) ∧
      ∀ read : X → Nat → Bool, ∃ bits : Nat → Bool, ∀ x, ∃ n, read x n ≠ bits n := by
  obtain ⟨X,K,L,e,f,o,num,test,unit,full,fresh,bounds⟩ := kc_full_model
  exact ⟨X,K,L,e,f,o,test,unit,full,fresh,bounds,kc_omit num⟩

#print axioms kc_omit
#print axioms kc_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
