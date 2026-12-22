import OPTriCycle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At base three, eleven copies would leave a square 11X free
    of three. Such a square returns to one at three. But X also
    returns to one, and eleven returns to two. -/
theorem op_quad_eleven {N U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (tt : am_mul Q e o t t N) (eleven : IntrinsicSum Q N d U)
    (pow : rpow_at Q e o t k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (second : DivisorRead Q e o x j u) (uv : SameRow Q u v)
    (pe : IntrinsicSum Q p e q) (hy : rc_count Q e o y) (dy : am_mul Q e o d y q)
    (hv : rc_count Q e o v) (yv : am_mul Q e o y v m) (ax : am_mul Q e o a x m)
    (odd : ¬ CountDvd Q e o d m) (free : ¬ CountDvd Q e o t x)
    (ov : ¬ CountDvd Q e o d v) (ua : am_mul Q e o U a v) : False := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have hu := count_add w (count_mul w ht.1 ht.1 tt) hd eleven
  have ha := (count_read_counts w power.2).1
  obtain ⟨g,_,uy⟩ := cd_mul w hu hy
  have ag := op_reassociate w (aq_comm w ua (cd_axis w ha)) uy (aq_comm w yv (cd_axis w hv))
  have ux := am_move w uy am_refl am_refl ((am_cancel w power.1 ag ax).mpr am_refl)
  have ox : ¬ CountDvd Q e o d x := fun dx =>
    odd (cd_trans w dx ⟨a,ha,aq_comm w ax (cd_axis w (count_read_counts w second.2).1)⟩)
  obtain ⟨z,hz,zz⟩ := (op_square_read w two second ox).mp
    (fun du => ov (cd_move w du am_refl uv))
  have tz : ¬ CountDvd Q e o t z := fun hit => free (cd_trans w hit ⟨z,hz,zz⟩)
  have xe := op_prime_return w ht three hz tz (rpow_succ (rpow_one w (cd_axis w hz)) two zz)
  have td : ¬ CountDvd Q e o t d := fun hit => read_no_back w ⟨e,one,am_one_live w,three⟩
    (divisor_within w ht.1 (roc_live w one two) hit)
  have ye := (op_cycle_once w two ht td pow power hp bp hy pe ((ri_double w two).mp dy) tt).1
  have xu := residue_mul w ht.1 ht.2.1 (residue_refl w hu ht.1 ht.2.1) ye ux
    (am_one_right w (cd_axis w hu))
  have du := residue_add_multiple w hd ht.1 ht.2.1 ht.1 tt (an_swap w eleven)
  have ed := residue_trans w ht.1 (residue_symm xe) (residue_trans w ht.1 xu (residue_symm du))
  obtain ⟨l,hl,tl⟩ := residue_gap_dvd w ht.1 one two ed
  exact ht.2.2.1 (factor_one w ht.1 hl tl).1

#print axioms op_quad_eleven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
