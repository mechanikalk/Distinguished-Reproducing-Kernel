import OPBandReading

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Once the return is seen, it persists at every band containing
    the input exactly until the endpoint reaches the norm. -/
theorem op_band_transfer (w : rw_marked Q e o f M D P)
    (first : OPBandValue Q e o m v) (next : OPBandValue Q e o n u)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xm : Within Q e o x m) (xn : Within Q e o x n)
    (xx : am_mul Q e o x x b) (be : IntrinsicSum Q b e p)
    (hit : CongruentCount Q e o p v e) :
    CongruentCount Q e o p u e ↔ Smaller Q e o n p := by
  have cover := ((op_band_test w first hx nx xm xx be).mp hit).2
  have test := op_band_test w next hx nx xn xx be
  exact ⟨fun ret => (test.mp ret).1,fun low => test.mpr ⟨low,cover⟩⟩

#print axioms op_band_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
