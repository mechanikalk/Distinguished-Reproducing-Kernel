import AbcParcelLaws
import AbcOddPowerDivides

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i k l n p q r t x y z : X}

/-- Recovered multiplication preserves a shared remainder at every power. -/
theorem abc_fold_modpow (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (same : CongruentCount Q e o p a b)
    (ax : rpow_at Q e o a k x) (by' : rpow_at Q e o b k y) :
    CongruentCount Q e o p x y := by
  have hb := (residue_counts w hp same).2
  refine rpow_induct ax (fun i u => ∀ v, rpow_at Q e o b i v → CongruentCount Q e o p u v)
    ?_ ?_ y by'
  · intro i u io ue v bv
    have uv := am_trans ue (am_rev ((rpow_zero_iff w (cd_axis w hb) io).mp bv))
    exact residue_of_row w hp np (count_move w (count_one w) (am_rev ue)) uv
  intro i j u U iu prev ij aU V bV
  obtain ⟨v,_,bv,_⟩ := rpow_total w (cd_axis w hb) (rpow_count iu)
  exact residue_mul w hp np same (prev v bv) aU ((rpow_step w bv ij).mp bV)

theorem abc_lift_modpow (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (same : CongruentCount Q e o p a b)
    (ax : rpow_at Q e o a k x) (by' : rpow_at Q e o b k y) :
    CongruentCount Q e o p x y :=
  abc_fold_modpow w hp.1 hp.2.1 same ax by'

/-- Reducing the exponent modulo p−1 leaves the same remainder modulo p. -/
theorem abc_lift_period (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hl : rc_count Q e o l) (lp : IntrinsicSum Q l e p)
    (ha : rc_count Q e o a) (pa : ¬ CountDvd Q e o p a)
    (ak : rpow_at Q e o a k x) (ar : rpow_at Q e o a r y)
    (div : CountDivision Q e o l k q r) : CongruentCount Q e o p x y := by
  obtain ⟨hq,_,_,t,lq,tr⟩ := div
  obtain ⟨z,_,al,_⟩ := rpow_total w (cd_axis w ha) hl
  obtain ⟨u,_,aq,_⟩ := rpow_total w (cd_axis w ha) hq
  obtain ⟨v,vl,ve⟩ := abc_unit_exponent w hp ha aq al (abc_prime_return w hp lp ha pa al)
  have at' := abc_power_iterate w aq vl (aq_comm w lq (cd_axis w hq))
  exact residue_mul_right w hp.1 hp.2.1 ve (abc_power_count w ha ar)
    ((rpow_add_iff w at' ar tr).mp ak) am_one_left

theorem abc_lift_restore (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hl : rc_count Q e o l) (lp : IntrinsicSum Q l e p)
    (ha : rc_count Q e o a) (pa : ¬ CountDvd Q e o p a)
    (ak : rpow_at Q e o a k x) (ke : CongruentCount Q e o l k e) :
    CongruentCount Q e o p x a := by
  obtain ⟨q,u,r,div,den⟩ := ke
  obtain ⟨z,_,ar,_⟩ := rpow_total w (cd_axis w ha) div.2.1
  exact residue_trans w hp.1 (abc_lift_period w hp hl lp ha pa ak ar div)
    (residue_symm (abc_lift_period w hp hl lp ha pa (rpow_one w (cd_axis w ha)) ar den))

/-- If the prime degree d does not divide p−1, the inverse degree restores
the base after taking the dth power. -/
theorem abc_lift_resolve (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hl : rc_count Q e o l) (lp : IntrinsicSum Q l e p)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (pd : CountPrime Q e o d) (td : IntrinsicSum Q t e d) (ht : rc_count Q e o t)
    (ad : rpow_at Q e o a d x) (bd : rpow_at Q e o b d y)
    (px : ¬ CountDvd Q e o p x) (same : CongruentCount Q e o p x y)
    (miss : ¬ CountDvd Q e o d l) : CongruentCount Q e o p a b := by
  have nl : ¬ SameRow Q l o := fun lo => hp.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w lp)))
  have cop : CountCoprime Q e o d l := by
    rintro q hq ⟨j,hj,qj⟩ ql
    rcases pd.2.2.2 q j hq hj qj with qe|je
    · exact qe
    have qd := am_congr w (am_one_right w (cd_axis w hq)) qj am_refl (am_rev je)
    exact (miss (cd_move w ql qd am_refl)).elim
  obtain ⟨i,hi,k,di,ke⟩ := count_inverse w pd.1 hl nl cop
  obtain ⟨A,_,at',_⟩ := rpow_total w (cd_axis w ha) ht
  obtain ⟨B,_,bt,_⟩ := rpow_total w (cd_axis w hb) ht
  have pa : ¬ CountDvd Q e o p a := fun h => px (cd_trans w h
    ⟨A,abc_power_count w ha at',(rpow_step w at' td).mp ad⟩)
  have pb : ¬ CountDvd Q e o p b := fun h => px (residue_dvd_transport w hp.1
    (residue_symm same) (cd_trans w h ⟨B,abc_power_count w hb bt,(rpow_step w bt td).mp bd⟩))
  obtain ⟨u,_,xi,_⟩ := rpow_total w (cd_axis w (abc_power_count w ha ad)) hi
  obtain ⟨v,_,yi,_⟩ := rpow_total w (cd_axis w (abc_power_count w hb bd)) hi
  have ua := abc_lift_restore w hp hl lp ha pa (abc_power_iterate w ad xi di) ke
  have vb := abc_lift_restore w hp hl lp hb pb (abc_power_iterate w bd yi di) ke
  exact residue_trans w hp.1 (residue_symm ua)
    (residue_trans w hp.1 (abc_lift_modpow w hp same xi yi) vb)

/-- Use B=(p−1)b as a counting representative of the negative of b modulo p. -/
theorem abc_lift_order (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hi : rc_count Q e o i)
    (ii : IntrinsicSum Q i i t) (td : IntrinsicSum Q t e d)
    (pd : CountPrime Q e o d) (ad : rpow_at Q e o a d x) (bd : rpow_at Q e o b d y)
    (xy : IntrinsicSum Q x y z) (hp : CountPrime Q e o p) (pz : CountDvd Q e o p z)
    (pc : ¬ CountDvd Q e o p c) (hl : rc_count Q e o l) (lp : IntrinsicSum Q l e p) :
    CountDvd Q e o d l := by
  refine (cd_decide w pd.1 hl).resolve_right ?_
  intro miss
  obtain ⟨ha,hb,_,_,_,ab,_⟩ := point
  have hx := abc_power_count w ha ad
  have hy := abc_power_count w hb bd
  have px : ¬ CountDvd Q e o p x := by
    intro div
    exact pc (cd_add w (abc_prime_of_power w hp ha ad div)
      (abc_prime_of_power w hp hb bd (cd_diff w hp.1 hy div pz xy)) ab)
  obtain ⟨B,hB,lb⟩ := cd_mul w hl hb
  obtain ⟨P',_,pb⟩ := cd_mul w hp.1 hb
  have Bb := ad_right w (an_group w) lp lb am_one_left pb
  have pP : CountDvd Q e o p P' := ⟨b,hb,pb⟩
  obtain ⟨U,_,Bd,_⟩ := rpow_total w (cd_axis w hB) pd.1
  have hU := abc_power_count w hB Bd
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨Z,Uy⟩ := plus U y
  obtain ⟨g,hg,pg⟩ := cd_trans w pP (abc_odd_power_divides w hB hb Bb hi ii td Bd bd Uy)
  obtain ⟨k,hk,pk⟩ := pz
  obtain ⟨G,zU⟩ := plus z U
  have xZ := az_rotate w xy (an_swap w Uy) zU
  have same := residue_trans w hp.1 (residue_add_multiple w hx hp.1 hp.2.1 hg pg xZ)
    (residue_symm (residue_add_multiple w hU hp.1 hp.2.1 hk pk (an_swap w zU)))
  have aB := abc_lift_resolve w hp hl lp ha hB pd td (count_add w hi hi ii) ad Bd px same miss
  exact pc (residue_dvd_transport w hp.1
    (residue_add_right w hp.1 hp.2.1 (residue_symm aB) hb Bb ab) pP)

#print axioms abc_fold_modpow
#print axioms abc_lift_modpow
#print axioms abc_lift_period
#print axioms abc_lift_restore
#print axioms abc_lift_resolve
#print axioms abc_lift_order

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
