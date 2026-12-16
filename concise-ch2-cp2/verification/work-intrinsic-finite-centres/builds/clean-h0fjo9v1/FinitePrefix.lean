import AxisEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s d : X}

namespace RealAxis
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- The sample at the cutoff lies in every earlier ball. Adding this
   centre through the cutoff also preserves compatibility with all
   the original balls, including those beyond the cutoff. -/
theorem prefix_centre (h : Basis.Basic Q e f i) (p : Spine Q e f o) (m : Mobile Q e f i)
    (pr : Printed Q e e U) (fast : FastGraph Q e U) (mj : Mark Q e j) :
    ∃ z, Radial Q e z ∧ U j z ∧
      (∀ k, Mark Q e k → Later Q e k j → ∀ x a, U k x → Radius Q e k a → Ball Q e x z a) ∧
      RealAxis.Compatible Q e (fun k x => U k x ∨ (x=z ∧ Later Q e k j)) := by
  obtain ⟨z,uz⟩ := printed_samples h (reprint i pr) j mj
  refine ⟨z,printed_radial p (.inl rfl) pr uz,uz,?_,?_⟩
  · intro k mk kj x a ux ra
    exact radius_fast m fast mk ra mk mj (now m mk) kj ux uz
  intro k s mk ms x y a b ux uy ra rb no
  have tail {r : X} (mr : Mark Q e r) : Tail Q e (Later Q e r) :=
    ⟨r,mr,fun _ _ t => t⟩
  obtain ⟨r,mr,kr,sr⟩ := take_sample m (both_tails m (tail mk) (tail ms))
  obtain ⟨v,uv⟩ := printed_samples h (reprint i pr) r mr
  have fits {l w t : X} (ml : Mark Q e l) (lr : Later Q e l r)
      (uw : U l w ∨ (w=z ∧ Later Q e l j)) (rt : Radius Q e l t) : Ball Q e w v t := by
    rcases uw with old | ⟨rfl,lj⟩
    · exact radius_fast m fast ml rt ml mr (now m ml) lr old uv
    exact radius_fast m fast ml rt mj mr lj lr uz uv
  exact no ⟨v,fits mk kr ux ra,fits ms sr uy rb⟩

#print axioms prefix_centre
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
