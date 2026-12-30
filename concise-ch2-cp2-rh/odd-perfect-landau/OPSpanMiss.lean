import OPSpanCost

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

/-- A prime multiplier is incompatible with the two readings
    at the full and half return lengths. -/
theorem op_span_miss {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hS : CountPrime Q e o S) (sd : ¬ CountDvd Q e o S d) (ds : ¬ CountDvd Q e o d S)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m) (sa : am_mul Q e o S a u) : False := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨L,ke⟩ := plus k e
  obtain ⟨r,_,ss⟩ := cd_mul w hS.1 hS.1
  obtain ⟨_,pt,X,i,B,h,hX,rx,_,scan,_,ph,_⟩ := op_prime_scale_exact w two three four five
    hS sd ds read odd perfect hp pow base am free sa ke ss
  obtain ⟨sm,_,op',om,ou,H,b,z,first,sb,mm⟩ :=
    op_prime_multiplier w two hS sd ds read odd perfect hp pow base am free sa
  have hb := (count_read_counts w first.2).2.2
  have dm := (ri_double w two).mpr mm
  have db := op_peel w hS hb sb hd sd ⟨m,(count_read_counts w base.2).1,dm⟩
  have miss : ¬ CountDvd Q e o l b := fun lb =>
    om (op_unscale w nd hd (op_four w two three four) dm
      (cd_trans w lb ⟨S,hS.1,aq_comm w sb (cd_axis w hb)⟩))
  obtain ⟨pl,J,hJ,nJ,oj,jj⟩ := op_span_length w two three four hp op' pow first ke db miss
  obtain ⟨T,_,tl⟩ := cd_mul w ht (rc_succ ht four)
  obtain ⟨g,hg,_,tg⟩ := op_twelve_bound w two three four tl hp pt pl
  have rm : CountDvd Q e o r m := ⟨X,hX,rx⟩
  have hit := op_unscale w hS.2.1 hS.1 ss sb (cd_add w rm rm mm)
  obtain ⟨j',hj,je⟩ := (rc_cases hJ).resolve_left nJ
  obtain ⟨y,_,pj,_⟩ := rpow_total w (cd_axis w hp.1) hj
  have hy := op_period_power_count w hp.1 pj
  obtain ⟨c',v,half,_,hv,_⟩ := divisor_read_exists w hy (op_pow_live w hp.2.1 pj)
  obtain ⟨x,_,py⟩ := cd_mul w hp.1 hy
  obtain ⟨Z,xe⟩ := plus x e
  have vz := op_span_split w hp pow first ke jj je pj half py xe
  have px := rpow_succ pj je py
  obtain ⟨sv,rp⟩ := op_span_root w two hS sd hp ss scan ph pow first ke jj nJ px hit xe hv vz
  obtain ⟨fp,fs⟩ := op_prime_scale_floor w two three four five hS sd ds read odd perfect
    hp pow base am free sa
  have fj := op_span_five w two three four five hS fs hp fp ss scan ph hJ nJ oj je pj half sv
  obtain ⟨I,hI,si⟩ := sv
  have zd := residue_add_right w hd nd (op_period_raise w hd nd (op_odd w two hp.1 op') px) one xe two
  obtain ⟨V,hV,dv⟩ := residue_dvd_transport w hd (residue_symm zd) (cd_self w hd)
  have iv := op_span_product w two hS ss hI si hV dv vz sb mm rx
  obtain ⟨W,_,sq⟩ := cd_mul w hJ hJ
  obtain ⟨q,K,G,U,hq,qd,power,hU,nU,gu,uw⟩ := op_span_donor w two hS ss hJ jj sq
    hp pow first ke sb hit mm base om ou sm sa rx
  have iu := op_span_other w two hS hp pj half je py xe hI si hV dv iv hq qd power hU nU gu
  exact op_span_cost w two three four five tl hp ⟨g,hg,tg⟩ hJ fj je pj half py ss rp hI si sq
    (within_trans w iu (divisor_within w hU (aq_live w sq nJ nJ) uw))

#print axioms op_span_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
