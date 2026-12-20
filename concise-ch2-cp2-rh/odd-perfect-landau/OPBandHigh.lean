import OPBandAbsorb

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

/-- A prime beyond the band misses the cubed product. If it divides one
    of the norms, its predecessor fits under the square of the endpoint,
    so its return repeats at every common multiple through that square. -/
theorem op_band_high (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o (OPResidueBand Q e o m) m a)
    (aa : am_mul Q e o a a l) (la : am_mul Q e o l a b) (mm : am_mul Q e o m m s)
    (all : ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d s → CountDvd Q e o d t)
    (pow : rpow_at Q e o b t v) (hx : rc_count Q e o x) (xm : Within Q e o x m)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n)
    (hp : CountPrime Q e o p) (mp : Smaller Q e o m p)
    (pn : CountDvd Q e o p n) : CongruentCount Q e o p v e := by
  obtain ⟨hm,ha⟩ := op_row_counts w prod
  have hl := count_mul w ha ha aa
  have hb := count_mul w hl ha la
  have pa := (op_band_all w prod).2.2 p hp mp
  have pl : ¬ CountDvd Q e o p l := fun div => (count_euclid w hp ha ha aa div).elim pa pa
  have pb : ¬ CountDvd Q e o p b := fun div => (count_euclid w hp hl ha la div).elim pl pa
  obtain ⟨d,hd,de⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nd : ¬ SameRow Q d o := fun h =>
    hp.2.2.1 (am_rev ((rc_add_zero w h).mp (an_swap w de)))
  have dc := (op_shift w (an_swap w de) (an_swap w ce)).mp
    (divisor_within w hp.1 (roc_live w (count_mul w hx hx xx) ce) pn)
  obtain ⟨u,_,xu⟩ := cd_mul w hx hm
  have cs := within_trans w (op_within_mul w hx xm xx xu)
    (op_within_mul w hm xm (aq_comm w xu (cd_axis w hm)) mm)
  have dt := all d hd nd (within_trans w dc cs)
  obtain ⟨y,_,by',_⟩ := rpow_total w (cd_axis w hb) hd
  exact op_multiple_return w hb hp.1 hp.2.1 by' pow dt (op_prime_return w hp de hb pb by')

#print axioms op_band_high
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
