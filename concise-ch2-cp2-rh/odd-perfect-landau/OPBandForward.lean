import OPBandBack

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

/-- The band contains x and stops below its prime norm p.
    Its product a therefore misses p, and the return at x²
    repeats at a² because x divides a. -/
theorem op_band_forward (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x b) (be : IntrinsicSum Q b e p)
    (xm : Within Q e o x m) (prod : OPRowProduct Q e o (OPResidueBand Q e o m) m a)
    (aa : am_mul Q e o a a l) (pow : rpow_at Q e o a l v)
    (mp : Smaller Q e o m p) (cover : CountCover Q e o p) : CongruentCount Q e o p v e := by
  have hb := count_mul w hx hx xx
  have hp := (count_image_prime w (rc_succ hb be) (roc_live w hb be)).mpr cover
  have ha := (op_row_counts w prod).2
  obtain ⟨_,all,avoid⟩ := op_band_all w prod
  have xa := all x hx nx xm
  have bl := op_pair_dvd w hx ha xa xa xx aa
  obtain ⟨u,_,ab,_⟩ := rpow_total w (cd_axis w ha) hb
  exact op_multiple_return w ha hp.1 hp.2.1 ab pow bl
    (op_prime_return w hp be ha (avoid p hp mp) ab)

#print axioms op_band_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
