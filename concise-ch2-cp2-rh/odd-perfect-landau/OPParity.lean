import CountReturn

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

/-- Divide the input by the doubled unit. If the divisor test fails,
    the recovered remainder has exactly the row of the unit. -/
theorem op_odd (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (odd : ¬ CountDvd Q e o d x) :
    CongruentCount Q e o d x e := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  obtain ⟨q,r,hq,hr,⟨b,hb,nb,rb⟩,a,dq,ar⟩ := residue_exists w hx hd nd
  obtain ⟨t,ht,tb⟩ := (rc_cases hb).resolve_left nb
  obtain ⟨u,rt⟩ := (an_group w).reversible.toProbeSum.total r t
  have ue := rc_injective w ((rc_add_step w tb rt).mp rb) two am_refl
  rcases count_partition w hr ht ((ag_rows w am_refl am_refl ue).mp rt) with ⟨ro,_⟩|⟨re,_⟩
  · exact (odd ⟨q,hq,am_move w dq am_refl am_refl ((rc_add_zero w ro).mp ar)⟩).elim
  exact residue_symm (residue_add_multiple w (count_one w) hd nd hq dq
    (an_swap w ((ag_rows w am_refl re am_refl).mp ar)))

/-- The two totals in the original divisor scan have a common
    remainder throughout. A hit adds one unit and one odd divisor. -/
theorem op_scan (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (odd : ¬ CountDvd Q e o d n) (read : DivisorRead Q e o n c s) :
    CongruentCount Q e o d s c := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  refine read.2 (fun _ j u => CongruentCount Q e o d u j) ?_ ?_
  · exact fun _ _ _ _ jo uo => residue_of_row w hd nd (rc_null uo) (am_trans uo (am_rev jo))
  rintro a b j u k v ha ih ab (⟨bn,jk,ub⟩|⟨_,jk,uv⟩)
  · have oddb := fun db => odd (cd_trans w db bn)
    exact residue_add w hd nd ih (op_odd w two (rc_succ ha ab) oddb) ub jk
  obtain ⟨hu,hj⟩ := residue_counts w hd ih
  exact residue_trans w hd (residue_symm (residue_of_row w hd nd hu uv))
    (residue_trans w hd ih (residue_of_row w hd nd hj jk))

/-- Perfection forces an even number of divisor rows at any odd
    endpoint. The endpoint itself is included in both readings. -/
theorem op_perfect (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (odd : ¬ CountDvd Q e o d n) (read : DivisorRead Q e o n c s)
    (perfect : IntrinsicSum Q n n s) :
    CountEven Q e o c ∧ ¬ CountPrime Q e o n := by
  have hd := rc_succ (count_one w) two
  have hn := (count_read_counts w read.2).1
  obtain ⟨a,_,dn⟩ := cd_mul w hd hn
  have g := an_group w
  have ds := am_move w dn am_refl am_refl
    (g.single (ad_right w g two am_one_left am_one_left dn) perfect)
  obtain ⟨k,hk,dk⟩ := residue_dvd_transport w hd (op_scan w two odd read) ⟨n,hn,ds⟩
  exact ⟨⟨k,hk,ad_right w g two am_one_left am_one_left dk⟩,
    fun hp => hp.2.2.1 (g.cancel perfect (divisor_prime w hp read).2 am_refl)⟩

/-- The same remainder comparison applied twice shows that an odd
    input can give a prime at its square plus one only at the unit. -/
theorem op_square_odd (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (odd : ¬ CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) :
    CountDvd Q e o d b ∧ (CountPrime Q e o b ↔ SameRow Q x e) := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have xe := op_odd w two hx odd
  have square := residue_mul w hd nd xe xe xx am_one_left
  have bd := residue_add w hd nd square (residue_refl w (count_one w) hd nd) ae two
  have div := residue_dvd_transport w hd (residue_symm bd) (cd_self w hd)
  refine ⟨div,?_,?_⟩
  · intro prime
    obtain ⟨k,hk,dk⟩ := div
    have same := count_prime_even w prime two hk
      (ad_right w (an_group w) two am_one_left am_one_left dk)
    exact (factor_one w hx hx (am_move w xx am_refl am_refl (rc_injective w ae two same))).1
  intro unit
  have one := am_congr w xx am_one_left unit unit
  have eb := (ag_rows w one am_refl am_refl).mp ae
  have nb := roc_live w (count_one w) eb
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  exact ⟨rc_succ (count_one w) eb,nb,fun be => am_one_live w (rc_injective w eb zero be),
    fun _ _ hr hs => factor_two w hr hs eb⟩

#print axioms op_odd
#print axioms op_scan
#print axioms op_perfect
#print axioms op_square_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
