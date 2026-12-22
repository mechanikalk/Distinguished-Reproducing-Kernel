import OPShiftBill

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


/-- Matching the power in the largest norm multiplicity leaves
    the index difference and the sum of the two actual inputs. -/
theorem op_shift_gap {F : X} (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (ha : rc_count Q e o a)
    (hp : CountPrime Q e o p) (miss : ¬ CountDvd Q e o p F)
    (hk : rc_count Q e o k) (hj : rc_count Q e o j)
    (fk : am_mul Q e o F k v) (av : IntrinsicSum Q a v x)
    (fj : am_mul Q e o F j u) (au : IntrinsicSum Q a u y)
    (xx : am_mul Q e o x x b) (be : IntrinsicSum Q b e c)
    (yy : am_mul Q e o y y l) (le : IntrinsicSum Q l e n)
    (peak : OPPrimePart Q e o p n c)
    (hr : rc_count Q e o r) (gap : IntrinsicSum Q k r j ∨ IntrinsicSum Q j r k)
    (xy : IntrinsicSum Q x y s) (rs : am_mul Q e o r s t) :
    OPPrimePart Q e o p n t := by
  have hx := count_add w ha (count_mul w hF hk fk) av
  have hy := count_add w ha (count_mul w hF hj fj) au
  have ht := count_mul w hr (count_add w hx hy xy) rs
  obtain ⟨d,hd,fr⟩ := cd_mul w hF hr
  obtain ⟨z,hz,ft⟩ := cd_mul w hF ht
  have ds := am_compose w fr rs ft
  intro i A pow an
  have ac := peak i A pow an
  have hA := op_period_power_count w hp.1 pow
  apply op_power_cancel w hp pow hF ht miss ft
  rcases gap with kj|jk
  · have xd := bezout_translate w (ag_distrib w kj fk fr fj) av au
    have bz := op_gap_difference w hx hd hy xd (an_swap w xy) xx ds yy
    exact cd_diff w hA hz ac an (bezout_translate w bz (an_swap w be) (an_swap w le))
  have yd := bezout_translate w (ag_distrib w jk fj fr fk) au av
  have lz := op_gap_difference w hy hd hx yd xy yy ds xx
  exact cd_diff w hA hz an ac (bezout_translate w lz (an_swap w le) (an_swap w be))

/-- Comparing the sums at the second maximum cancels their
    common first input and the offset. -/
theorem op_shift_linear {F : X} (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (hp : CountPrime Q e o p) (miss : ¬ CountDvd Q e o p F)
    (fh : am_mul Q e o F h v) (av : IntrinsicSum Q a v x)
    (fj : am_mul Q e o F j u) (au : IntrinsicSum Q a u y)
    (bx : IntrinsicSum Q b x c) (by' : IntrinsicSum Q b y s)
    (peak : OPPrimePart Q e o p s c)
    (hr : rc_count Q e o r) (gap : IntrinsicSum Q h r j ∨ IntrinsicSum Q j r h) :
    OPPrimePart Q e o p s r := by
  obtain ⟨d,hd,fr⟩ := cd_mul w hF hr
  intro i A pow an
  have ac := peak i A pow an
  have hA := op_period_power_count w hp.1 pow
  apply op_power_cancel w hp pow hF hr miss fr
  rcases gap with hj|jh
  · exact cd_diff w hA hd ac an (bezout_translate w
      (bezout_translate w (ag_distrib w hj fh fr fj) av au) bx by')
  exact cd_diff w hA hd an ac (bezout_translate w
    (bezout_translate w (ag_distrib w jh fj fr fh) au av) by' bx)

#print axioms op_shift_gap
#print axioms op_shift_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
