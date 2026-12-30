import OPPrimePart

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

/-- A prime power shared by the two norms divides the difference
    of the squares. Removing the square of the stride leaves the
    product of the index gap and the index sum. -/
theorem op_peak_distance (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hp : CountPrime Q e o p) (miss : ¬ CountDvd Q e o p d)
    (hk : rc_count Q e o k) (hj : rc_count Q e o j)
    (dk : am_mul Q e o d k x) (dj : am_mul Q e o d j y)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (yy : am_mul Q e o y y l) (be : IntrinsicSum Q l e n)
    (hxBound : OPPrimePart Q e o p n b) (hh : rc_count Q e o h)
    (gap : IntrinsicSum Q k h j ∨ IntrinsicSum Q j h k)
    (sum : IntrinsicSum Q k j s) (mul : am_mul Q e o h s c) :
    OPPrimePart Q e o p n c := by
  have hx := count_mul w hd hk dk
  have hy := count_mul w hd hj dj
  have hs := count_add w hk hj sum
  have hc := count_mul w hh hs mul
  obtain ⟨r,hr,dh⟩ := cd_mul w hd hh
  obtain ⟨t,_,ds⟩ := cd_mul w hd hs
  obtain ⟨u,hu,dd⟩ := cd_mul w hd hd
  obtain ⟨v,hv,uc⟩ := cd_mul w hu hc
  have rt := aq_quad w dd mul dh ds uc
  have xy := ag_distrib w sum dk dj ds
  have free : ¬ CountDvd Q e o p u := fun pu =>
    (count_euclid w hp hd hd dd pu).elim miss miss
  intro i A pow An
  have Ab := hxBound i A pow An
  have hA := op_period_power_count w hp.1 pow
  apply op_power_cancel w hp pow hu hc free uc
  rcases gap with kh|jh
  · have xr := ag_distrib w kh dk dh dj
    have av := op_gap_difference w hx hr hy xr (an_swap w xy) xx rt yy
    exact cd_diff w hA hv Ab An (bezout_translate w av (an_swap w ae) (an_swap w be))
  have yr := ag_distrib w jh dj dh dk
  have lv := op_gap_difference w hy hr hx yr xy yy rt xx
  exact cd_diff w hA hv An Ab (bezout_translate w lv (an_swap w be) (an_swap w ae))

#print axioms op_peak_distance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
