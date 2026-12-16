import FrameBridgeForm
import FrameBridgeOperations

/-! Carry both signed tables and their measurement domains. The argument keeps all witnesses relational.
    Cross-type version of NativeStateSymmetryMetrics. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FrameBridge
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial)

variable {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop}
variable {e f o x y z : X} {g i j u v w : Y}
variable {q t : X} {a b : Y}

variable (p : Spine Q e f o) (sp : Spine P g i j) (d : Bridge Q P D) (m : D e g)
include p sp d m

theorem xfer_dual (sign : Bool) :
    ∀ {x y z u v w}, D x u → D y v → D z w →
      (Dual Q e sign x y z ↔ Dual P g sign u v w) := by
  intro x y z u v w dx dy dz
  refine xfer_via_exists d fun da => and_congr (xfer_form p sp d m sign dx dy da) ?_
  cases sign
  · exact xfer_via_exists d fun dr => and_congr (xfer_cube p sp d m da dr)
      (or_congr (and_congr (d.origin dr) (d.origin dz)) (xfer_times p sp d m dr dz m))
  · exact xfer_cube p sp d m da dz

theorem xfer_denom (sign : Bool) :
    ∀ {x y z u v w}, D x u → D y v → D z w →
      (Projective.denom Q e sign x y z ↔ Projective.denom P g sign u v w) := by
  intro x y z u v w dx dy dz
  exact xfer_via_exists d fun da => and_congr (xfer_form p sp d m sign dx dx da)
    (xfer_via_exists d fun db => and_congr (xfer_form p sp d m sign dy dy db) (xfer_times p sp d m da db dz))

theorem xfer_domain (sign : Bool) (dx : D x u) (dy : D y v) :
    Projective.domain Q e sign x y ↔ Projective.domain P g sign u v :=
  xfer_via_exists d fun dv => and_congr (xfer_denom p sp d m sign dx dy dv)
    (not_congr (d.origin dv))

theorem xfer_metric (sign : Bool) (dx : D x u) (dy : D y v) (dq : D q a) (dt : D t b) :
    Projective.metric Q e sign x y q t ↔ Projective.metric P g sign u v a b := by
  refine xfer_via_exists d fun dz => and_congr (xfer_denom p sp d m sign dx dy dz) ?_
  refine xfer_via_exists d fun dr => and_congr (xfer_times p sp d m dz dr m) ?_
  refine xfer_via_exists d fun da => and_congr (xfer_form p sp d m sign dx dy da) ?_
  refine xfer_via_exists d fun db => and_congr (xfer_star p sp d m da db) ?_
  exact xfer_via_exists d fun dc => and_congr (xfer_times p sp d m da db dc)
    (and_congr (xfer_times p sp d m dc dr dt) (xfer_plus p sp d m dt dq m))

theorem xfer_quadrance (sign : Bool) :
    ∀ {x y z u v w}, D x u → D y v → D z w →
      (Projective.quadrance Q e sign x y z ↔ Projective.quadrance P g sign u v w) :=
  fun dx dy dq => xfer_via_exists d fun dt => xfer_metric p sp d m sign dx dy dq dt

theorem xfer_spread (sign : Bool) :
    ∀ {x y z u v w}, D x u → D y v → D z w →
      (Projective.spread Q e sign x y z ↔ Projective.spread P g sign u v w) :=
  fun dx dy dt => xfer_via_exists d fun dq => xfer_metric p sp d m sign dx dy dq dt

#print axioms xfer_dual
#print axioms xfer_denom
#print axioms xfer_domain
#print axioms xfer_metric
#print axioms xfer_quadrance
#print axioms xfer_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FrameBridge
