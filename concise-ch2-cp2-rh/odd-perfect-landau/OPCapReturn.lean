import OPCapReturnPair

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

/-- Both sides of the exponent split return up to sign
    at the full donor power, with the common multiplier v. -/
theorem op_cap_return {A B L Y W X' G C T H H' : X}
    (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k A) (ke : IntrinsicSum Q k e L) (first : DivisorRead Q e o A i B)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j Y) (scan : DivisorRead Q e o Y l W)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q) (hg : rc_count Q e o g)
    (px : rpow_at Q e o p x X') (gx : am_mul Q e o g X' W) (gh : am_mul Q e o g h G)
    (hv : rc_count Q e o v) (vb : am_mul Q e o v B b) (div : CountDvd Q e o Y b)
    (ux : am_mul Q e o u x n) (lc : IntrinsicSum Q n c L) (cd : IntrinsicSum Q c d x)
    (pc : rpow_at Q e o p c C) (pd : rpow_at Q e o p d T) (gu : rpow_at Q e o G u H)
    (hg' : am_mul Q e o H G H') (hd : am_mul Q e o H' T t)
    (vc : am_mul Q e o v C a) (vh : am_mul Q e o v H r) (vt : am_mul Q e o v t s) :
    (CongruentCount Q e o Y a r ∨ ∃ z, IntrinsicSum Q a r z ∧ CountDvd Q e o Y z) ∧
    (CongruentCount Q e o Y s v ∨ ∃ z, IntrinsicSum Q s v z ∧ CountDvd Q e o Y z) := by
  rcases op_cap_return_pair w hp pow ke first hq full scan hh he hg px gx gh
      hv vb div ux lc cd pc pd gu hg' hd vc vh vt with ⟨left,right⟩|⟨left,right⟩
  · exact ⟨.inl left,.inr right⟩
  exact ⟨.inr left,.inl right⟩

/-- If the donor power already divides the original reading,
    the two comparisons hold without a multiplier. -/
theorem op_cap_return_one {A B L Y W X' G C T H H' : X}
    (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k A) (ke : IntrinsicSum Q k e L) (first : DivisorRead Q e o A i B)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j Y) (scan : DivisorRead Q e o Y l W)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q) (hg : rc_count Q e o g)
    (px : rpow_at Q e o p x X') (gx : am_mul Q e o g X' W) (gh : am_mul Q e o g h G)
    (div : CountDvd Q e o Y B)
    (ux : am_mul Q e o u x n) (lc : IntrinsicSum Q n c L) (cd : IntrinsicSum Q c d x)
    (pc : rpow_at Q e o p c C) (pd : rpow_at Q e o p d T) (gu : rpow_at Q e o G u H)
    (hg' : am_mul Q e o H G H') (hd : am_mul Q e o H' T t) :
    (CongruentCount Q e o Y C H ∨ ∃ z, IntrinsicSum Q C H z ∧ CountDvd Q e o Y z) ∧
    (CongruentCount Q e o Y t e ∨ ∃ z, IntrinsicSum Q t e z ∧ CountDvd Q e o Y z) :=
  op_cap_return w hp pow ke first hq full scan hh he hg px gx gh (count_one w)
    am_one_left div ux lc cd pc pd gu hg' hd am_one_left am_one_left am_one_left

#print axioms op_cap_return
#print axioms op_cap_return_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
