import OPDonorTriple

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

/-- The full power giving p either supplies the excluded cycle
    or its comparison with the remaining reading forces 2p < v. -/
theorem op_donor_double (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (base : DivisorRead Q e o m c s) (odd : ¬ CountDvd Q e o d m)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v)
    (pv : am_mul Q e o p v s) (pe : IntrinsicSum Q p e q)
    (hy : rc_count Q e o y) (dy : am_mul Q e o d y q) (yv : am_mul Q e o y v m)
    (pm : am_mul Q e o p m g) (og : ¬ CountDvd Q e o d g)
    (dp : am_mul Q e o d p z) : Smaller Q e o z v := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have nv : ¬ SameRow Q v o := fun vo => base.1 ((am_zero w yv).mpr (.inr vo))
  have ov : ¬ CountDvd Q e o d v := fun dv => odd (cd_trans w dv
    ⟨y,hy,aq_comm w yv (cd_axis w hv)⟩)
  obtain ⟨r,t',l',i,g',hr,rm,_,rt,rl,read,pg⟩ := op_donor w base hp ⟨v,hv,pv⟩
  obtain ⟨k,a,x,h,b,j,u,rk,pow,ax,_,power,second,_,bu⟩ := op_split_read w hr base
  have la := rpow_congr w rl pow am_refl (tally_unique w (hit_weight w r) rt rk)
  have gb := (divisor_read_unique w read power la).2
  obtain ⟨f',hf,pf⟩ := cd_move w pg am_refl gb
  have hu := (count_read_counts w second.2).2.2
  have div := op_unscale w hp.2.1 hf pf pv ⟨u,hu,bu⟩
  obtain ⟨z',mm⟩ := plus m m
  have dm := (ri_double w two).mpr mm
  have qv := am_compose w dy yv dm
  have ha := (count_read_counts w power.2).1
  have hx := (count_read_counts w second.2).1
  obtain ⟨n,_,fv⟩ := cd_mul w hf hv
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      (law.reversible.toProbeSum.zero (ra_origin w) e).1 de),fun _ _ hi hj => factor_two w hi hj two⟩
  have op' : ¬ CountDvd Q e o d p := fun dp' => og (cd_trans w dp' ⟨m,(count_read_counts w base.2).1,pm⟩)
  have ob : ¬ CountDvd Q e o d b := fun db =>
    ov (cd_trans w ((count_euclid w pd hp.1 hf pf db).resolve_left op') div)
  have or' : ¬ CountDvd Q e o d r := fun dr => odd (cd_trans w dr rm)
  obtain ⟨a',_,ta⟩ := cd_mul w (rc_succ hd three) ha
  have am : CountDvd Q e o a m := ⟨x,hx,ax⟩
  rcases op_donor_triple w two three hr or' pow power ob hp hf pf hv ov div pe qv
      (cd_add w am am mm) fv ta with low|⟨fe,av⟩
  · obtain ⟨b',_,db⟩ := cd_mul w hd (count_read_counts w power.2).2.2
    have zf := am_compose w dp pf db
    exact (op_bound w hv (count_mul w hd hp.1 dp)).resolve_left fun vz =>
      read_no_back w (op_power_odd_bound w two three hr or' pow power db ta)
        (within_trans w low (op_within_mul w hf vz fv (aq_comm w zf (cd_axis w hf))))
  have bp := am_congr w pf (am_one_right w (cd_axis w hp.1)) am_refl fe
  have uv := (am_cancel w hp.2.1 (am_move w bu bp am_refl am_refl) pv).mpr am_refl
  have xy := (am_cancel w nv (am_move w ax av am_refl am_refl)
    (aq_comm w yv (cd_axis w hv))).mpr am_refl
  have xx := (ag_rows w xy xy am_refl).mpr ((ri_double w two).mp dy)
  exact (op_no_cycle w two three four og hp
    ⟨r,k,a,h,b,x,j,u,q,m,hr,pow,power,bp,second,am_trans uv (am_rev av),pe,xx,ax,pm⟩).elim

#print axioms op_donor_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
