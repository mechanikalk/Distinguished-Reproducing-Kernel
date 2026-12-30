import OPThreeSplit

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

/-- When 3σ(p^k) is twice an odd square, σ(p^k) contains
    exactly one two and at least one three. If p also returns
    modulo three at one, its length reaches six. -/
theorem op_three_size (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (twelve : am_mul Q e o t l r) (hp : CountPrime Q e o p)
    (odd : ¬ CountDvd Q e o d p) (pt : CongruentCount Q e o t p e)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m) (om : ¬ CountDvd Q e o d m)
    (tb : am_mul Q e o t b z) (mm : IntrinsicSum Q m m z) (ke : IntrinsicSum Q k e j) :
    Within Q e o r p ∧ Within Q e o g k ∧ ∃ i, rc_count Q e o i ∧ IntrinsicSum Q i i j := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := count_prime_three w two three
  have td := fixed_small_nonmultiple w ht.1 ht.2.1 hd nd ⟨e,count_one w,am_one_live w,three⟩
  have dt : ¬ CountDvd Q e o d t := by
    intro hit
    obtain ⟨v,hv,dv⟩ := cd_diff w hd (count_one w) (cd_self w hd) hit three
    exact am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero
      (ra_origin w) e).1 (factor_one w hd hv dv).1)
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  have hm := count_mul w hy hy yy
  have dm := (ri_double w two).mpr mm
  have db := op_peel w ht hb tb hd td ⟨m,hm,dm⟩
  have miss : ¬ CountDvd Q e o l b := fun lb =>
    om (op_unscale w nd hd (op_four w two three four) dm
      (cd_trans w lb ⟨t,ht.1,aq_comm w tb (cd_axis w hb)⟩))
  have pl := (op_both_classes w two three four hp odd pow power db miss).1
  obtain ⟨x,hx,_,rx⟩ := op_twelve_bound w two three four twelve hp pt pl
  have tm := (count_euclid w ht hd hm dm ⟨b,hb,tb⟩).resolve_left td
  have ty := (count_euclid w ht hy hy yy tm).elim (fun h => h) (fun h => h)
  obtain ⟨u,_,tt⟩ := cd_mul w ht.1 ht.1
  have um := op_pair_dvd w ht.1 hy ty ty tt yy
  have div := op_unscale w ht.2.1 ht.1 tt tb (cd_add w um um mm)
  obtain ⟨v,_,pa⟩ := cd_mul w hp.1 ha
  have tj := ((op_power_hit w hp ht pow power pa ke).2 pt).mp div
  have ok := (op_power_parity w two hp odd pow power).mp db
  have jd := residue_add_right w hd nd (op_odd w two (rpow_count pow) ok) (count_one w) ke two
  have dj := residue_dvd_transport w hd (residue_symm jd) (cd_self w hd)
  have jt : ¬ SameRow Q j t := fun eq => dt (cd_move w dj am_refl eq)
  obtain ⟨z',six⟩ := (an_group w).reversible.toProbeSum.total t t
  have tg := az_rotate w four two five
  have eg := az_rotate w (an_swap w three) (an_swap w tg) (an_swap w six)
  have bound := op_twice w ht.1 (roc_live w (rpow_count pow) ke) tj jt six
  obtain ⟨i,hi,di⟩ := dj
  exact ⟨⟨x,hx,rx⟩,(op_shift w eg (an_swap w ke)).mp bound,i,hi,(ri_double w two).mp di⟩

#print axioms op_three_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
