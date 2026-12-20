import OPCycleSeven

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

/-- The cycle is stated only in terms of the two smaller scans and
    the successor of p. Neither perfection nor a size inequality
    occurs in its definition. -/
def OPDivisorCycle (Q : X → X → Prop) (e o n p : X) : Prop :=
  ∃ r k a h b x j u q m, CountPrime Q e o r ∧ rpow_at Q e o r k a ∧
    DivisorRead Q e o a h b ∧ SameRow Q b p ∧
    DivisorRead Q e o x j u ∧ SameRow Q u a ∧ IntrinsicSum Q p e q ∧
    IntrinsicSum Q x x q ∧ am_mul Q e o a x m ∧ am_mul Q e o p m n

/-- A prime exceeding the cubic cutoff must occur once. In the
    complement its full donor and the remaining scan form a cycle. -/
theorem op_cycle_cases (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (pp : am_mul Q e o p p a) (ap : am_mul Q e o a p b) :
    Smaller Q e o b s ∨ OPDivisorCycle Q e o n p := by
  have hn := (count_read_counts w read.2).1
  have ha := count_mul w hp.1 hp.1 pp
  have hb := count_mul w ha hp.1 ap
  obtain ⟨m,hm,pm⟩ := id pn
  rcases cd_decide w hp.1 hm with ⟨k,hk,pk⟩|free
  · have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
    have an : CountDvd Q e o a n := ⟨k,hk,am_compose w pp pk pm⟩
    obtain ⟨h,_,aa⟩ := cd_mul w ha ha
    have drop := op_power_square_limit w two three four read odd perfect hp pow an aa
    have na := aq_live w pp hp.2.1 hp.2.1
    have bh := divisor_within w hb (aq_live w aa na na) ⟨p,hp.1,am_compose w ap pp aa⟩
    exact .inl ((op_bound w (count_add w hn hn perfect) hb).resolve_left
      (fun sb => read_no_back w drop (within_trans w ⟨n,hn,perfect⟩ (within_trans w sb bh))))
  obtain ⟨i,q,prime,_⟩ := divisor_read_exists w hp.1 hp.2.1
  have pe := (divisor_prime w hp prime).2
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  have hd := rc_succ (count_one w) two
  have bd := residue_add_right w hd (roc_live w (count_one w) two)
    (op_odd w two hp.1 op') (count_one w) pe two
  obtain ⟨y,hy,dy⟩ := residue_dvd_transport w hd (residue_symm bd) (cd_self w hd)
  have nm : ¬ SameRow Q m o := fun mo => read.1 ((am_zero w pm).mpr (.inr mo))
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩)
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  obtain ⟨v,hv,pv,yv⟩ := (op_exchange w two hp (rpow_one w (cd_axis w hp.1))
    pm free prime base read hy dy).mp perfect
  rcases op_cycle_source w two base om hp hv pv pe hy dy yv with low|cycle
  · obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
    have qv := am_compose w dy yv ((ri_double w two).mpr mm)
    have nv : ¬ SameRow Q v o := fun vo => nm ((am_zero w yv).mpr (.inr vo))
    exact .inl ((op_cycle_cubes w hp pm ap mm perfect).1 (op_cycle_low w hp hv nv low pe qv pp))
  obtain ⟨r,k,g,h,f',x,j',u',hr,_,pow,first,bp,second,ua,xx,ax,_⟩ := cycle
  exact .inr ⟨r,k,g,h,f',x,j',u',q,m,hr,pow,first,bp,second,ua,pe,xx,ax,pm⟩

#print axioms OPDivisorCycle
#print axioms op_cycle_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
