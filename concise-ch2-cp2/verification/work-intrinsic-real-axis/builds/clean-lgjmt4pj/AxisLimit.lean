import AxisRate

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

/- The touching condition is negative. A smaller target radius and
   located squared distances supply actual positive ball witnesses. -/
theorem touch_end (_h : Basis.Basic Q e f i) (p : Spine Q e f o) (anc : Anchor Q e)
    (m : Mobile Q e f i) (loc : ∀ z, SquareValue Q e f z → Located Q e z)
    (pr : Printed Q e e U) (rz : Radial Q e z) (tch : Touches Q e U z) :
    End Q e U z := by
  intro t pt
  obtain ⟨a,pa,dbl⟩ := pos_half m pt
  obtain ⟨b,pb,chain⟩ := close_three m pa
  obtain ⟨j,c,mj,rc,inside⟩ := radius_cofinal m pb
  refine ⟨j,mj,?_⟩
  intro k mk jk x ux
  have rx := sr_axis m (word_ratio p m pr ux)
  obtain ⟨d,rd,_⟩ := radius_exists m mk
  apply ball_slack p anc m loc rx rz pa dbl
  intro no
  apply tch k mk x d ux rd b pb
  rintro ⟨v,xv,zv⟩
  exact no (chain rx (inside (radius_shrink m mj mk jk rc rd xv))
    (.inl rfl) (ball_reverse m pb zv))

/- A single sample after both marks lies in both marked balls. -/
theorem speed_compatible (h : Basis.Basic Q e f i) (m : Mobile Q e f i)
    (pr : Printed Q e e U) (fast : FastGraph Q e U) : Compatible Q e U := by
  intro j k mj mk x y a b ux uy ra rb no
  have tail {r : X} (mr : Mark Q e r) : Tail Q e (Later Q e r) :=
    ⟨r,mr,fun _ _ t => t⟩
  obtain ⟨r,mr,jr,kr⟩ := take_sample m (both_tails m (tail mj) (tail mk))
  obtain ⟨v,uv⟩ := printed_samples h (reprint i pr) r mr
  exact no ⟨v,radius_fast m fast mj ra mj mr (now m mj) jr ux uv,
    radius_fast m fast mk rb mk mr (now m mk) kr uy uv⟩

#print axioms touch_end
#print axioms speed_compatible
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
