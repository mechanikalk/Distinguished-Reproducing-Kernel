import BTTally
import BTLength

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- The projective count is zero or one modulo three.
    The number one more than the prime gives the remaining case. -/
theorem bt_live (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) (spin : BTSpin Q e o p h)
    (hd : rc_count Q e o d) (pd : ¬ CountDvd Q e o p d)
    (cube : hs_cube Q e o d c) (total : BQCount Q e o p c N)
    (ep : IntrinsicSum Q e p R) : ¬ SameRow Q N R := by
  intro nr
  have prime := count_prime_three w two (an_swap w en)
  obtain ⟨b,_,qb,be⟩ := bt_length w two en hp spin
  have bn := az_rotate w be two (an_swap w ep)
  rcases bt_tally w two en hp pn spin hd pd cube total with ⟨hit,_⟩|⟨u,qu,ue,_⟩
  · have hn := rc_succ (count_one w) two
    obtain ⟨l,hl,ql⟩ := cd_diff w prime.1 hn qb (cd_move w hit am_refl nr) bn
    have le := (factor_two w prime.1 hl two ql).resolve_left prime.2.2.1
    have qn := am_congr w (am_one_right w (cd_axis w prime.1)) ql am_refl (am_rev le)
    have ne := rc_injective w (an_swap w en) two qn
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ne)
  have up := rc_injective w ue (an_swap w ep) nr
  obtain ⟨l,hl,ql⟩ := cd_diff w prime.1 (count_one w) qb (cd_move w qu am_refl up) be
  exact prime.2.2.1 (factor_one w prime.1 hl ql).1

#print axioms bt_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
