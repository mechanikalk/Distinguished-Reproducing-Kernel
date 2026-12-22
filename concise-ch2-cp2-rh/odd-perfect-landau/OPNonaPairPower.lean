import OPNonaPairMiss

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

/-- A factor carrying the prime power and three carries the full reading. -/
theorem op_nona_pair_pass (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ht : CountPrime Q e o t) (pt : ¬ SameRow Q p t)
    (ph : rpow_at Q e o p h b) (tb : am_mul Q e o t b z)
    (tg : CountDvd Q e o t g) (bg : CountDvd Q e o b g) : CountDvd Q e o z g := by
  obtain ⟨a,ha,ta⟩ := tg
  have miss := op_distinct_free w ht hp (fun tp => pt (am_rev tp))
  have ba := op_power_cancel w hp ph ht.1 ha miss ta bg
  exact op_pair_dvd w (op_period_power_count w hp.1 ph) ha (cd_self w ht.1) ba tb ta

/-- Both factors have a three. The prime power goes into one of them,
    so the whole first reading fits into the larger factor. -/
theorem op_nona_pair_limit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hp : CountPrime Q e o p) (pt : ¬ SameRow Q p t)
    (hq : rc_count Q e o q) (qe : CongruentCount Q e o t q e)
    (ye : CongruentCount Q e o t y e) (qq : am_mul Q e o q q x)
    (qm : IntrinsicSum Q q e m) (xm : IntrinsicSum Q x m z)
    (ph : rpow_at Q e o p h b) (tb : am_mul Q e o t b z) (pz : CountDvd Q e o p z)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (qg : IntrinsicSum Q q g y)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o) (ym : IntrinsicSum Q y m v)
    (gv : am_mul Q e o g v a) (ba : CountDvd Q e o b a) : Within Q e o z v := by
  have ht := count_prime_three w two three
  have hz := count_mul w ht.1 (op_period_power_count w hp.1 ph) tb
  rcases cd_decide w hp.1 hg with pg|miss
  · have free := op_nona_pair_miss w two three hp pt hq qq qm xm pz qg ym pg
    have bg := op_power_cancel w hp ph hv hg free (aq_comm w gv (cd_axis w hv)) ba
    have tg := residue_gap_dvd w ht.1 hg qg (residue_trans w ht.1 qe (residue_symm ye))
    have zg := op_nona_pair_pass w hp ht pt ph tb tg bg
    have gy : Within Q e o g y := ⟨q,hq,an_swap w qg⟩
    have yv : Within Q e o y v := ⟨m,rc_succ hq qm,ym⟩
    exact within_trans w (divisor_within w hz ng zg) (within_trans w gy yv)
  have bv := op_power_cancel w hp ph hg hv miss gv ba
  have md := residue_add_right w ht.1 ht.2.1 qe (count_one w) qm two
  have vt := residue_add w ht.1 ht.2.1 md ye (an_swap w ym) three
  have tv := residue_dvd_transport w ht.1 (residue_symm vt) (cd_self w ht.1)
  exact divisor_within w hz nv (op_nona_pair_pass w hp ht pt ph tb tv bv)

#print axioms op_nona_pair_pass
#print axioms op_nona_pair_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
