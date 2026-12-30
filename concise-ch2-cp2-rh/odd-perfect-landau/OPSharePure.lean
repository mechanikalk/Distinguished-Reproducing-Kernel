import OPSharePureSplit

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

/-- A full q-power with reading in A gives a return of that
    reading at every modulus q·t dividing B. Its predecessor
    contains q exactly once, so the power t divides the length. -/
theorem op_share_pure_return {L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e L) (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (full : rpow_at Q e o q j x) (nj : ¬ SameRow Q j o) (scan : DivisorRead Q e o x c s)
    (sa : CountDvd Q e o s a) (pt : rpow_at Q e o q i t)
    (qt : am_mul Q e o q t y) (yb : CountDvd Q e o y b) : CountDvd Q e o t L := by
  obtain ⟨ha,_,hb⟩ := count_read_counts w first.2
  obtain ⟨hx,_,hs⟩ := count_read_counts w scan.2
  obtain ⟨n,ps⟩ := op_local_factor w hp pow hs sa
  obtain ⟨g,_,ge⟩ := (rc_cases hs).resolve_left (divisor_prefix_live w hx scan.2 scan.1).2
  obtain ⟨u,hu,qu,miss⟩ := op_sum_predecessor w hq full scan nj am_refl ge
  obtain ⟨r,hr,re⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨z,_,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨l,_,rb⟩ := cd_mul w hr hb
  have el := an_swap w (op_geometric w hp pow first re pa rb)
  obtain ⟨v,hv,yv⟩ := cd_trans w yb ⟨r,hr,aq_comm w rb (cd_axis w hb)⟩
  have hy := count_mul w hq.1 (op_period_power_count w hq.1 pt) qt
  have ny := aq_live w qt hq.2.1 (op_pow_live w hq.2.1 pt)
  have ze := residue_symm (residue_add_multiple w (count_one w) hy ny hv yv el)
  obtain ⟨a',_,sl,back⟩ := op_local_iterate w hy ny (rpow_succ pow ke pa) ze ps
  exact op_return_order w two hq oq pt hq.1 hq.2.1 (cd_self w hq.1) hu miss qu
    (an_swap w ge) qt sl back

/-- The multiplier can supply part or all of each prime power.
    After each base is removed, the remaining power divides v·L.
    The odd reading makes C a square, so C divides (v·L)². -/
theorem op_share_pure {C L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e L) (hv : rc_count Q e o v) (vb : am_mul Q e o v b z)
    (base : DivisorRead Q e o C c s) (oc : ¬ CountDvd Q e o d C)
    (sa : CountDvd Q e o s a) (cz : CountDvd Q e o C z)
    (vl : am_mul Q e o v L l) (ll : am_mul Q e o l l n) : CountDvd Q e o C n := by
  have hd := rc_succ (count_one w) two
  have ae := op_period_raise w hd (roc_live w (count_one w) two) (op_odd w two hp.1 odd) pow
  have os : ¬ CountDvd Q e o d s := by
    intro ds
    obtain ⟨i,hi,di⟩ := residue_dvd_transport w hd ae (cd_trans w ds sa)
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hi di).1)
  obtain ⟨y,hy,yy⟩ := (op_square_read w two base oc).mp os
  have hL := rc_succ (rpow_count pow) ke
  apply op_assemble_square w hy yy base.1 (count_mul w hv hL vl) ll
  intro q j x r hq qc tally full hr qr _
  have xc := (multiplicity_power_test w hq tally full).mpr
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  rcases op_share_pure_split w hq full hr qr hv (count_read_counts w first.2).2.2 vb
    (cd_trans w xc cz) with rv|⟨g,t,i,u,gv,pt,gt,qt,ub⟩
  · exact cd_trans w rv ⟨L,hL,vl⟩
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hq full q).1 am_refl)
  obtain ⟨m,W,scan,_,hW,_⟩ := divisor_read_exists w hx nx
  have ws := op_donor_return w base hq tally full scan (cd_self w hW)
  have tl := op_share_pure_return w two hp pow first ke hq (fun dq => oc (cd_trans w dq qc))
    full ((multiplicity_support w hq tally).mp qc) scan (cd_trans w ws sa) pt qt ub
  exact op_pair_dvd w (op_period_power_count w hq.1 pt) hL gv tl gt vl

#print axioms op_share_pure_return
#print axioms op_share_pure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
