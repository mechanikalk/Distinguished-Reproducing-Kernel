import OPThreeSize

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

/-- The two factors of m are bounded separately at the same length
    j=k+1. One lies below 3^j and the other divides (3j)². -/
theorem op_three_scan (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) (ne : ¬ SameRow Q p t)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (base : DivisorRead Q e o m c u) (om : ¬ CountDvd Q e o d m)
    (ou : ¬ CountDvd Q e o d u) (ta : am_mul Q e o t a u)
    (tb : am_mul Q e o t b z) : ¬ IntrinsicSum Q m m z := by
  intro mm
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  obtain ⟨g,five⟩ := plus l e
  obtain ⟨n,_,twelve⟩ := cd_mul w ht.1 hl
  obtain ⟨q,r,v,i,x,f',h',b',y,c',s,hq,oq,qt,qq,rv,qi,qx,xe,pb,tf,pf,hy,yy,rest,sa⟩ :=
    op_three_split w two three hp odd ne pow ta base om ou
  have hr := count_mul w hq.1 hq.1 qq
  have hv := count_mul w hy hy yy
  have hm := count_mul w hr hv rv
  have vm : CountDvd Q e o v m := ⟨r,hr,aq_comm w rv (cd_axis w hv)⟩
  have ov : ¬ CountDvd Q e o d v := fun dv => om (cd_trans w dv vm)
  have qm := cd_trans w (show CountDvd Q e o q r from ⟨q,hq.1,qq⟩) ⟨v,hv,rv⟩
  have qb := (count_euclid w hq ht.1 (count_read_counts w power.2).2.2 tb
    (cd_add w qm qm mm)).resolve_left (by
      rintro ⟨k',hk',qk⟩
      have ke := (ht.2.2.2 q k' hq.1 hk' qk).resolve_left hq.2.2.1
      exact qt (am_rev (am_congr w qk (am_one_right w (cd_axis w hq.1)) am_refl ke)))
  have pt := (op_triple_class w two three hp hq.1 qi qx xe pf).resolve_left ne
  obtain ⟨j,ke⟩ := plus k e
  have hj := rc_succ (rpow_count pow) ke
  obtain ⟨m',hm',sq⟩ := (op_square_read w two base om).mp ou
  obtain ⟨np,gk,i',hi',ii⟩ := op_three_size w two three four five twelve hp odd pt
    pow power hm' sq om tb mm ke
  obtain ⟨z',_,trip,_⟩ := rpow_total w (cd_axis w ht.1) hj
  have hz := (tally_input w ((multiplicity_power w ht trip t).1 am_refl)).1
  have rz := op_period_three w two three hp hq oq pb qq qi qx xe tf pow power qb ke hi' ii trip
  obtain ⟨k',hk',tj⟩ := cd_mul w ht.1 hj
  obtain ⟨l',hl',kk⟩ := cd_mul w hk' hk'
  have nk := aq_live w tj ht.2.1 (roc_live w (rpow_count pow) ke)
  obtain ⟨N,R,I,S,pr,nk',ar,last,zs⟩ := op_third_repeat w two three hp pt pow power ke tj tb
  have vl := divisor_within w hv (aq_live w kk nk nk) (op_square_cycle w two hp pr rest
    (cd_trans w sa ar) last (cd_trans w (cd_add w vm vm mm) zs) ov hy yy nk' kk)
  obtain ⟨a',_,zl⟩ := cd_mul w hz hl'
  obtain ⟨g',_,zv⟩ := cd_mul w hz hv
  have ma := op_target_bound w hv rz rv zv (op_within_mul w hz vl zv zl)
  obtain ⟨d',dd⟩ := plus a' a'
  have zd := op_within_mul w hd ma ((ri_double w two).mpr mm) ((ri_double w two).mpr dd)
  have ud := within_trans w (op_within_mul w ht.1 (op_sum_bound w power) ta tb) zd
  exact read_no_back w (op_growth_three w two three four five twelve hp.1 np
    pow ke trip tj kk zl dd ta gk) ud

#print axioms op_three_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
