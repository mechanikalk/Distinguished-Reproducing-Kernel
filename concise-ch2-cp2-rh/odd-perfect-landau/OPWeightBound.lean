import OPFaceFar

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

/-- Put i+1=j and write the preceding power x as 1+lt with
    t at least i. Since l and j reach two, x reaches j+1.
    Thus t+x reaches 2j, and the next power is 1+l(t+x). -/
theorem op_weight_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hq : CountPrime Q e o q)
    (odd : ¬ CountDvd Q e o d q) (hj : Within Q e o d j)
    (pow : rpow_at Q e o q j y) (read : DivisorRead Q e o y h b)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e q) (je : IntrinsicSum Q j e s)
    (jl : am_mul Q e o j l v) (vv : IntrinsicSum Q v v z) :
    Smaller Q e o s z ∧ Smaller Q e o z b := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w one two,fun de => am_one_live w (rc_injective w two
      (law.reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ ha hb => factor_two w ha hb two⟩
  have nl : ¬ SameRow Q l o := fun lo =>
    hq.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  have div := residue_gap_dvd w hd hl (an_swap w le) (residue_symm (op_odd w two hq.1 odd))
  have dl := divisor_within w hd nl div
  obtain ⟨r,hr,dr⟩ := id hj
  obtain ⟨i,ei⟩ := plus e r
  have hi := count_add w one hr ei
  have ij := an_swap w (az_rotate w two ei dr)
  have hj' := rpow_count pow
  have hv := count_mul w hj' hl jl
  have hz := count_add w hv hv vv
  obtain ⟨p,jj⟩ := plus j j
  have jp := (ri_double w two).mpr jj
  constructor
  · have ej := within_trans w (show Within Q e o e d from ⟨e,one,two⟩) hj
    have sp := (op_shift w je jj).mpr ej
    have pv := op_within_mul w hj' dl (aq_comm w jp (cd_axis w hj')) jl
    have nv := aq_live w jl (roc_live w hi ij) nl
    exact (op_bound w hz (rc_succ hj' je)).resolve_left (fun zs =>
      read_no_back w ⟨v,hv,nv,vv⟩ (within_trans w zs (within_trans w sp pv)))
  obtain ⟨x,_,qx,_⟩ := rpow_total w (cd_axis w hq.1) hi
  have xy := (rpow_step w qx ij).mp pow
  obtain ⟨g,f',t,a,_,_,_,hg,lg,ig,lt,ea,_⟩ := op_return_triangle w pd hl div (an_swap w le) qx
  have hf := count_mul w hl hg lg
  have ht := count_add w hi hf ig
  have hx := count_add w one (count_mul w hl ht lt) ea
  obtain ⟨k,ii⟩ := plus i i
  have jk := (op_shift w ij ii).mpr (show Within Q e o e i from ⟨r,hr,ei⟩)
  have it : Within Q e o i t := ⟨f',hf,ig⟩
  obtain ⟨a',_,li⟩ := cd_mul w hl hi
  have ka := op_target_bound w hi dl ((ri_double w two).mpr ii) li (op_within_mul w hl it li lt)
  have sx := (op_shift w (an_swap w je) ea).mpr (within_trans w jk ka)
  obtain ⟨u,tx⟩ := plus t x
  obtain ⟨m,_,lu⟩ := cd_mul w hl (count_add w ht hx tx)
  obtain ⟨n,_,lx⟩ := cd_mul w hl hx
  have em := az_rotate w ea (ag_distrib w tx lt lx lu) (ad_right w law (an_swap w le) am_one_left lx xy)
  obtain ⟨c,ts⟩ := plus t s
  have is' := az_rotate w ij (an_swap w je) jj
  have pu := within_trans w ((op_shift w (an_swap w is') (an_swap w ts)).mpr it)
    ((op_shift w ts tx).mpr sx)
  obtain ⟨z',_,lp⟩ := cd_mul w hl (count_add w hj' hj' jj)
  have lj := aq_comm w jl (cd_axis w hl)
  have lz := am_move w lp am_refl am_refl (law.single (ag_distrib w jj lj lj lp) vv)
  have zm := op_within_mul w hl pu lz lu
  exact (op_bound w (count_read_counts w read.2).2.2 hz).resolve_left (fun bz =>
    read_no_back w ⟨e,one,am_one_live w,an_swap w em⟩ (within_trans w (op_sum_bound w read)
      (within_trans w bz zm)))

#print axioms op_weight_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
