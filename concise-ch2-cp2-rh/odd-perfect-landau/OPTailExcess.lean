import OPTailExchange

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

/-- A full power whose prime exceeds 2B+1 cannot remove all
    the excess in B·σ(n) ≥ B·n+n. The same comparison holds
    on the complement with the coefficient doubled. -/
theorem op_tail_excess {B D' C : X} (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (bb : IntrinsicSum Q B B D') (de : IntrinsicSum Q D' e C)
    (read : DivisorRead Q e o n c s)
    (bn : am_mul Q e o B n r) (bs : am_mul Q e o B s t)
    (excess : ∃ i, IntrinsicSum Q r n i ∧ Within Q e o i t)
    (hp : CountPrime Q e o p) (cp : Smaller Q e o C p)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (base : DivisorRead Q e o m l u) (am : am_mul Q e o a m n)
    (bu : am_mul Q e o b u s) (dm : am_mul Q e o D' m v) (du : am_mul Q e o D' u j) :
    ∃ i, IntrinsicSum Q v m i ∧ Within Q e o i j := by
  obtain ⟨i,ri,it⟩ := excess
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨hm,_,hu⟩ := count_read_counts w base.2
  obtain ⟨H,be⟩ := (an_group w).reversible.toProbeSum.total B e
  obtain ⟨E,hh⟩ := (an_group w).reversible.toProbeSum.total H H
  have hH := rc_succ hB be
  have hC := rc_succ (count_add w hB hB bb) de
  have ce := (rc_add_step w be (an_swap w (az_rotate w bb be de))).mp hh
  obtain ⟨R,_,hr⟩ := cd_mul w hH (count_read_counts w read.2).1
  have rt : Within Q e o R t := within_trans w
    ((op_shift w (ad_right w (an_group w) be bn am_one_left hr) ri).mpr
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩) it
  obtain ⟨x,_,cb⟩ := cd_mul w hC hb
  obtain ⟨y,_,ea⟩ := cd_mul w (rc_succ hC ce) ha
  obtain ⟨g,hg,_,xg⟩ := op_scan_ceiling w hp pow power hC ce (op_many_succ w cp ce) cb ea
  obtain ⟨z,_,cm⟩ := cd_mul w hC hm
  exact ⟨z,ad_right w (an_group w) de dm am_one_left cm,
    op_tail_exchange w hB be bb de hh ha power.1 hb hm hu am bu hr bs rt cb ea ⟨g,hg,xg⟩ cm du⟩

/-- The unit reading leaves no positive gap. -/
theorem op_tail_pick {B : X} (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o n c s)
    (bn : am_mul Q e o B n r) (bs : am_mul Q e o B s t)
    (excess : ∃ i, IntrinsicSum Q r n i ∧ Within Q e o i t) :
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p n := by
  apply count_prime_factor w (count_read_counts w read.2).1 read.1
  intro ne
  obtain ⟨i,ri,it⟩ := excess
  have se := (divisor_read_unique w read (readings_unit w).1 ne).2
  have tr := am_congr w bs bn am_refl (am_trans se (am_rev ne))
  exact read_no_back w ⟨n,(count_read_counts w read.2).1,read.1,ri⟩
    (within_trans w it ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr tr⟩)

#print axioms op_tail_excess
#print axioms op_tail_pick
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
