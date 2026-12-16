import ReturnResidualBlock
import ReturnResidualPhase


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

/-- The polar return and commutation of the unitary factors force
    full scalar commutation. The first use of the Cayley transform
    centralizes every unitary, the second centralizes every scalar. -/
theorem rs_abelian (p : Spine Q e f o)
    (pol : ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d c, SquareValue Q e f b ∧ UnitFactor Q e f d ∧
        Times Q e f d d c ∧ Times Q e f c b a)
    (unit : ∀ {a b}, UnitFactor Q e f a → UnitFactor Q e f b → CommutesAt Q e f a b) : Abelian Q e f := by
  obtain ⟨i,phase⟩ := rs_phase_unanchored p pol
  have ui : UnitFactor Q e f i := by
    obtain ⟨j,a,m,_⟩ := phase
    exact ⟨j,a,m⟩
  have center : ScalarCentre Q e f i := rs_centre p pol phase (fun ud => unit ui ud)
  have promote {t} (rt : Radial Q e t)
      (all : ∀ {u}, UnitFactor Q e f u → CommutesAt Q e f t u) :
      ScalarCentre Q e f t := by
    intro x z tx
    refine skew_total p rt ?_ phase center tx
    exact fun a h => skew_commute p rt (fun {x y} b m => all ⟨y,b,m⟩) a h
  have first {u} (a : UnitFactor Q e f u) : ScalarCentre Q e f u :=
    promote a.radial (fun b => unit a b)
  intro x y z xy
  have rx := (product_axes xy).1
  exact promote rx (fun a => ScalarCentre.at_point p (first a) a.radial rx) xy

#print axioms rs_abelian
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
