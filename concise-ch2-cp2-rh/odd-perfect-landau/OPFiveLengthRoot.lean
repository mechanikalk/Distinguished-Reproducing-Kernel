import OPForty

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Suppose 5 divides m=y² and σ(m)=5p^k with p in the unit class
    modulo four. If y has only one five, σ(25) divides p^k. Its
    three terms give class three modulo four, excluding this case. -/
theorem op_five_length_root (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m c u)
    (qa : am_mul Q e o q a u) (hy : rc_count Q e o y) (yy : am_mul Q e o y y m)
    (qm : CountDvd Q e o q m) (qq : am_mul Q e o q q r) : CountDvd Q e o r y := by
  have hq := op_five_prime w two three four five
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  have qy : CountDvd Q e o q y := (count_euclid w hq hy hy yy qm).elim (fun h => h) (fun h => h)
  obtain ⟨x,hx,qx⟩ := qy
  have hit : CountDvd Q e o q x := by
    apply (cd_decide w hq.1 hx).resolve_right
    intro miss
    obtain ⟨v,hv,xx⟩ := cd_mul w hx hx
    have rv := aq_quad w qx qx qq xx yy
    have nv : ¬ SameRow Q v o := fun vo => base.1 ((am_zero w rv).mpr (.inr vo))
    have free : ¬ CountDvd Q e o q v := fun qv =>
      (count_euclid w hq hx hx xx qv).elim miss miss
    have sq := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
    obtain ⟨i,s,scan,_,hs,_⟩ :=
      divisor_read_exists w (count_mul w hq.1 hq.1 qq) (aq_live w qq hq.2.1 hq.2.1)
    obtain ⟨j,g,rest,_,hg,_⟩ := divisor_read_exists w hv nv
    obtain ⟨qs,sg⟩ := op_chain_product w hq sq free rv scan rest base
    have sa := op_peel w hq ha qa hs qs ⟨g,hg,sg⟩
    obtain ⟨n,pn⟩ := op_local_factor w hp pow hs sa
    have se := op_multiple_return w hp.1 hl nl (rpow_one w (cd_axis w hp.1)) pn
      ⟨n,rpow_count pn,am_one_left⟩ pl
    have qe := residue_symm (residue_add_multiple w (count_one w) hl nl (count_one w)
      (am_one_right w (cd_axis w hl)) (an_swap w five))
    have st := op_power_residue w hq sq scan hl nl qe three
    have et := residue_trans w hl (residue_symm se) st
    exact fixed_small_nonmultiple w hl nl hd nd ⟨d,hd,nd,az_rotate w three two four⟩
      (residue_gap_dvd w hl hd (an_swap w three) et)
  obtain ⟨b,hb,qb⟩ := hit
  exact ⟨b,hb,am_compose w qq qb qx⟩

/-- For an odd prime q dividing p−1, every power of q dividing
    σ(p^k) divides k+1. Take the full predecessor p−1 as the
    initial multiple in the return calculation. -/
theorem op_power_length_order (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (odd : ¬ CountDvd Q e o d q)
    (pq : CongruentCount Q e o q p e) (pow : rpow_at Q e o p k a)
    (power : DivisorRead Q e o a h b) (ke : IntrinsicSum Q k e j)
    (qi : rpow_at Q e o q i v) (vb : CountDvd Q e o v b) : CountDvd Q e o v j := by
  obtain ⟨r,hr,re⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nr : ¬ SameRow Q r o := fun ro => hp.2.2.1 (am_rev ((rc_add_zero w ro).mp (an_swap w re)))
  have qr := residue_gap_dvd w hq.1 hr (an_swap w re) (residue_symm pq)
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨hv,nv⟩ := tally_input w ((multiplicity_power w hq qi q).1 am_refl)
  obtain ⟨x,_,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨s,_,rb⟩ := cd_mul w hr hb
  obtain ⟨g,hg,rv⟩ := cd_mul w hr hv
  obtain ⟨n,hn,gn⟩ := op_pair_dvd w hv hb (cd_self w hr) vb rv rb
  have se := op_geometric w hp pow power re pa rb
  have xe := residue_symm (residue_add_multiple w (count_one w) hg (aq_live w rv nr nv)
    hn gn (an_swap w se))
  have free : ¬ CountDvd Q e o q e := by
    rintro ⟨l,hl,ql⟩
    exact hq.2.2.1 (factor_one w hq.1 hl ql).1
  exact op_return_order w two hq odd qi hr nr qr (count_one w) free
    (am_one_right w (cd_axis w hr)) (an_swap w re) rv (rpow_succ pow ke pa) xe

#print axioms op_five_length_root
#print axioms op_power_length_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
