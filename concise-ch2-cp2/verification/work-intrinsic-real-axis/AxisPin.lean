import AxisTouch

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

/- Unit words are fixed by conjugation, so their separated endpoint
   is fixed as well. Any one sample in the final unit ball bounds it. -/
theorem touch_pin (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i)
    (loc : ∀ z, SquareValue Q e f z → Located Q e z)
    (sep : Continuity.Separated Q e f) (pr : Printed Q e e U)
    (rz : Radial Q e z) (hit : Touches Q e U z) :
    Adjoint Q e f z z ∧ Continuity.Finite Q e f z ∧
      ∀ w, Radial Q e w → Touches Q e U w → w=z := by
  have lim := touch_end h p anc m loc pr rz hit
  have print := reprint i pr
  have pin (w : X) (rw : Radial Q e w) (v : End Q e U w) : w=z := by
    apply endpoint_equal m sep rw rz v lim
    intro j mj
    obtain ⟨x,u⟩ := printed_samples h print j mj
    exact ⟨x,u,u⟩
  refine ⟨?_,?_,fun w rw v => pin w rw (touch_end h p anc m loc pr rw v)⟩
  · obtain ⟨w,zw⟩ := adjoint_exists p rz
    have ends : End Q e U w := by
      intro t pt
      apply tail_map (at_end lim pt)
      intro _ _ near x u
      exact star_ball m pt (near x u) (sr_fixed m (word_ratio p m pr u))
        (adjoint_conjugate p anc zw)
    exact pin w zw.1 ends ▸ zw
  obtain ⟨j,mj,near⟩ := take_sample m (at_end lim (pos_unit m))
  obtain ⟨x,u⟩ := printed_samples h print j mj
  obtain ⟨_,_,_,_,out⟩ := print
  obtain ⟨_,_,v⟩ := (out j x).mp u
  exact finite_near m (expr_finite m h.turning v) (pos_unit m)
    (ball_reverse m (pos_unit m) (near x u))

#print axioms touch_pin
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
