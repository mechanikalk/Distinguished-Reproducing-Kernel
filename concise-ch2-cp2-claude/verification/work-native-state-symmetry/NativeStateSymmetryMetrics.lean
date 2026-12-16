import NativeStateSymmetryForm
import NativeStateSymmetryOperations

/-! Transport both signs of the kernel and metric. The hyperbolic relation remains restricted to its own domain. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (p : Spine Q e f o) (sp : Spine P g i j) (d : Bridge Q P D) (m : D e g)
include p sp d m

theorem carry_dual (sign : Bool) : Carries D (Dual Q e sign) (Dual P g sign) := by
  intro x y z u v w dx dy dz
  refine via_exists d fun da => and_congr (carry_form p sp d m sign dx dy da) ?_
  cases sign
  · exact via_exists d fun dr => and_congr (carry_cube p sp d m da dr)
      (or_congr (and_congr (d.origin dr) (d.origin dz)) (carry_times p sp d m dr dz m))
  · exact carry_cube p sp d m da dz

theorem carry_denom (sign : Bool) :
    Carries D (Projective.denom Q e sign) (Projective.denom P g sign) := by
  intro x y z u v w dx dy dz
  have a : Carries D (Projective.form Q e sign) (Projective.form P g sign) := carry_form p sp d m sign
  exact via_exists d fun da => and_congr (a dx dx da)
    (via_exists d fun db => and_congr (a dy dy db) (carry_times p sp d m da db dz))

theorem carry_domain (sign : Bool) (dx : D x u) (dy : D y v) :
    Projective.domain Q e sign x y ↔ Projective.domain P g sign u v :=
  via_exists d fun dv => and_congr (carry_denom p sp d m sign dx dy dv)
    (not_congr (d.origin dv))

theorem carry_metric (sign : Bool) (dx : D x u) (dy : D y v) (dq : D q a) (dt : D t b) :
    Projective.metric Q e sign x y q t ↔ Projective.metric P g sign u v a b := by
  refine via_exists d fun dz => and_congr (carry_denom p sp d m sign dx dy dz) ?_
  refine via_exists d fun dr => and_congr (carry_times p sp d m dz dr m) ?_
  refine via_exists d fun da => and_congr (carry_form p sp d m sign dx dy da) ?_
  refine via_exists d fun db => and_congr (carry_star p sp d m da db) ?_
  exact via_exists d fun dc => and_congr (carry_times p sp d m da db dc)
    (and_congr (carry_times p sp d m dc dr dt) (carry_plus p sp d m dt dq m))

theorem carry_quadrance (sign : Bool) :
    Carries D (Projective.quadrance Q e sign) (Projective.quadrance P g sign) :=
  fun dx dy dq => via_exists d fun dt => carry_metric p sp d m sign dx dy dq dt

theorem carry_spread (sign : Bool) :
    Carries D (Projective.spread Q e sign) (Projective.spread P g sign) :=
  fun dx dy dt => via_exists d fun dq => carry_metric p sp d m sign dx dy dq dt

#print axioms carry_dual
#print axioms carry_denom
#print axioms carry_domain
#print axioms carry_metric
#print axioms carry_quadrance
#print axioms carry_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
