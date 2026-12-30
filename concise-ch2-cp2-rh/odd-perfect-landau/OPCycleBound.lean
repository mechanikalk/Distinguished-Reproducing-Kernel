import OPCycleExact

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

/-- The second reading forces the base of the power to reach seven.
    The first reading then gives the sharper geometric bound. -/
theorem op_cycle_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g) (six : IntrinsicSum Q t t i) (seven : IntrinsicSum Q i e y)
    (odd : ¬ CountDvd Q e o d n)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p a) (ap : am_mul Q e o a p b)
    (tb : am_mul Q e o t b j) (yn : am_mul Q e o y n z) (cycle : OPDivisorCycle Q e o n p) :
    Smaller Q e o j z := by
  obtain ⟨r,k,v,h,f',x,c,u,q,m,hr,pow,first,bp,second,ua,pe,xx,vx,pm⟩ := cycle
  have hv := (count_read_counts w first.2).1
  have hx := (count_read_counts w second.2).1
  have hm := count_mul w hv hx vx
  have mn : CountDvd Q e o m n := ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩
  have nk : ¬ SameRow Q k o := by
    intro ko
    have ve := rpow_congr w pow (rpow_zero (cd_axis w hr.1)) am_refl ko
    exact hp.2.2.1 (am_trans (am_rev bp) (divisor_read_unique w first (readings_unit w).1 ve).2)
  have rv := (multiplicity_support w hr ((multiplicity_power w hr pow r).1 am_refl)).mpr nk
  have or' : ¬ CountDvd Q e o d r := fun dr =>
    odd (cd_trans w (cd_trans w (cd_trans w dr rv) ⟨x,hx,vx⟩) mn)
  have ox : ¬ CountDvd Q e o d x := fun dx =>
    odd (cd_trans w (cd_trans w dx ⟨v,hv,aq_comm w vx (cd_axis w hx)⟩) mn)
  have yr := op_cycle_seven w two three four five six seven hr or' pow second ua ox hp pe xx
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hi := count_add w ht ht six
  obtain ⟨s,_,ip⟩ := cd_mul w hi hp.1
  obtain ⟨s',_,yv⟩ := cd_mul w (rc_succ hi seven) hv
  have low := op_scan_ceiling w hr pow first hi seven yr (am_move w ip am_refl (am_rev bp) am_refl) yv
  exact op_cycle_scale w ht six seven hp hv hx pe xx vx pm ip yv low pp ap tb yn

/-- Every prime of an odd perfect count satisfies 3p³ < 7n. -/
theorem op_prime_sevenths (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g) (six : IntrinsicSum Q t t i) (seven : IntrinsicSum Q i e y)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (pp : am_mul Q e o p p a) (ap : am_mul Q e o a p b)
    (tb : am_mul Q e o t b j) (yn : am_mul Q e o y n z) :
    Smaller Q e o j z := by
  rcases op_cycle_cases w two three four read odd perfect hp pn pp ap with bs|cycle
  · have hd := rc_succ (count_one w) two
    have ht := rc_succ hd three
    have hn := (count_read_counts w read.2).1
    obtain ⟨u,_,tn⟩ := cd_mul w ht hn
    obtain ⟨v,_,in'⟩ := cd_mul w (count_add w ht ht six) hn
    obtain ⟨g',_,ts⟩ := cd_mul w ht (count_add w hn hn perfect)
    have eq := (an_group w).single (ag_distrib w perfect tn tn ts)
      (ad_right w (an_group w) six tn tn in')
    have jv := op_growth_three_scale w ht (roc_live w hd three) bs tb (am_move w ts am_refl am_refl eq)
    have vn := ad_right w (an_group w) seven in' am_one_left yn
    apply (op_bound w (count_mul w (rc_succ (count_add w ht ht six) seven) hn yn)
      (count_mul w ht (count_mul w (count_mul w hp.1 hp.1 pp) hp.1 ap) tb)).resolve_left
    exact fun zj => read_no_back w jv (within_trans w ⟨n,hn,vn⟩ zj)
  exact op_cycle_bound w two three four five six seven odd hp pp ap tb yn cycle

#print axioms op_cycle_bound
#print axioms op_prime_sevenths
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
