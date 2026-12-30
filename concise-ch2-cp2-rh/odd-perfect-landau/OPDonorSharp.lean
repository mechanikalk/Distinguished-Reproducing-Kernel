import OPCycleSize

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

/-- A return from p+1 gives r dividing j+1. For odd j the latter
    is even, so it reaches at least twice the odd prime r. -/
theorem op_donor_twice_back (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hj : rc_count Q e o j) (oj : ¬ CountDvd Q e o d j) (hp : CountPrime Q e o p)
    (pj : am_mul Q e o p j b) (pe : IntrinsicSum Q p e q)
    (rq : CountDvd Q e o r q) (le : IntrinsicSum Q l e r)
    (lb : am_mul Q e o l b x) (ra : am_mul Q e o r a y)
    (xe : IntrinsicSum Q x e y) (ll : IntrinsicSum Q l l s) : Within Q e o s j := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨u,_,qj⟩ := cd_mul w (rc_succ hp.1 pe) hj
  obtain ⟨c,_,rb⟩ := cd_mul w hr.1 hb
  obtain ⟨z,je⟩ := plus j e
  obtain ⟨v,yu⟩ := plus y u
  have bj := ad_right w law pe pj am_one_left qj
  have xb := ad_right w law le lb am_one_left rb
  have rv := cd_add w (show CountDvd Q e o r y from ⟨a,ha,ra⟩) (cd_trans w rq ⟨j,hj,qj⟩) yu
  have cz := raq_medial w xe bj xb (an_swap w je) yu
  have rz := cd_diff w hr.1 (rc_succ hj je) ⟨b,hb,rb⟩ rv cz
  have hd := rc_succ (count_one w) two
  have zd := residue_add_right w hd (roc_live w (count_one w) two)
    (op_odd w two hj oj) (count_one w) je two
  have dz := residue_dvd_transport w hd (residue_symm zd) (cd_self w hd)
  obtain ⟨m,lr⟩ := plus l r
  obtain ⟨n,rr⟩ := plus r r
  have nz := op_twice w hr.1 (roc_live w hj je) rz
    (fun zr => odd (cd_move w dz am_refl zr)) rr
  have sm := bezout_translate w le ll lr
  have mn := bezout_translate w le (an_swap w lr) rr
  exact within_trans w ⟨e,count_one w,sm⟩ ((op_shift w (an_swap w mn) (an_swap w je)).mp nz)

/-- The return bounds twice the donor power by jv. Without a return,
    a divides v and v divides jv. Only two equalities can avoid doubling. -/
theorem op_donor_sharp (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o) (div : CountDvd Q e o j v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z)
    (az : CountDvd Q e o a z) (jv : am_mul Q e o j v u)
    (oj : ¬ CountDvd Q e o d j) (as' : IntrinsicSum Q a a c) :
    Within Q e o c u ∨ (SameRow Q j e ∧ SameRow Q a v) := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have rv := cd_axis w hv
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨i,hi,ji⟩ := div
  rcases cd_decide w hr.1 (rc_succ hp.1 pe) with rq|miss
  · left
    obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
    have nl : ¬ SameRow Q l o := fun lo =>
      hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
    obtain ⟨s,hs,se⟩ := (rc_cases hl).resolve_left nl
    have ns : ¬ SameRow Q s o := by
      intro so
      have el := (rc_add_zero w so).mp (an_swap w se)
      exact odd (cd_move w (cd_self w (rc_succ (count_one w) two)) am_refl
        (law.single ((ag_rows w el am_refl am_refl).mp two) le))
    obtain ⟨x,_,lb⟩ := cd_mul w hl hb
    obtain ⟨y,_,ra⟩ := cd_mul w hr.1 ha
    have xe := op_geometric w hr pow power le ra lb
    obtain ⟨f',ll⟩ := plus l l
    have fj := op_donor_twice_back w two hr odd ha hb hj oj hp pj pe rq le lb ra xe ll
    obtain ⟨n,hn,lv⟩ := cd_mul w hl hv
    have an : Within Q e o a n := by
      have iv := divisor_within w hi nv ⟨j,hj,aq_comm w ji (cd_axis w hi)⟩
      obtain ⟨c',_,sv⟩ := cd_mul w hs hv
      have vn : Smaller Q e o v n :=
        ⟨c',count_mul w hs hv sv,aq_live w sv ns nv,ad_right w law (an_swap w se) am_one_left sv lv⟩
      obtain ⟨g,hg,ng,ig⟩ := (op_bound w hn hi).resolve_left
        (fun ni => read_no_back w vn (within_trans w ni iv))
      obtain ⟨m,hm,pv⟩ := cd_mul w hp.1 hv
      have bi := am_compose w pj ji pv
      have mv := ad_right w law pe pv am_one_left qv
      obtain ⟨j',_,lm⟩ := cd_mul w hl hm
      have hz := count_mul w (rc_succ hp.1 pe) hv qv
      obtain ⟨t,_,lz⟩ := cd_mul w hl hz
      obtain ⟨d',_,yi⟩ := cd_mul w (count_mul w hr.1 ha ra) hi
      have fi := ad_right w law xe (am_compose w lb bi lm) am_one_left yi
      have dg := bezout_translate w ig fi (ag_distrib w mv lm lv lz)
      have ad : CountDvd Q e o a d' :=
        cd_trans w ⟨r,hr.1,aq_comm w ra (cd_axis w ha)⟩ ⟨i,hi,yi⟩
      have at' := cd_trans w az ⟨l,hl,aq_comm w lz (cd_axis w hz)⟩
      have ag := cd_diff w ha hg ad at' dg
      exact within_trans w (divisor_within w ha ng ag) ⟨i,hi,an_swap w ig⟩
    obtain ⟨m,_,fv⟩ := cd_mul w (count_add w hl hl ll) hv
    have nn := ad_right w law ll lv lv fv
    exact within_trans w (op_within_mul w (rc_succ (count_one w) two) an
      ((ri_double w two).mpr as') ((ri_double w two).mpr nn))
      (op_within_mul w hv fj (aq_comm w fv rv) (aq_comm w jv rv))
  have av := op_power_cancel w hr pow (rc_succ hp.1 pe) hv miss qv az
  have nj : ¬ SameRow Q j o := fun jo => nv ((am_zero w ji).mpr (.inl jo))
  have nu := aq_live w jv nj nv
  have vu : CountDvd Q e o v u := ⟨j,hj,aq_comm w jv rv⟩
  rcases hs_row_cases w a v with eq|diff
  · rcases hs_row_cases w j e with je|ne
    · exact .inr ⟨je,eq⟩
    have uv : ¬ SameRow Q u v := fun same =>
      ne ((am_cancel w nv (aq_comm w jv rv) (am_one_right w rv)).mpr same)
    exact .inl (op_twice w hv nu vu uv ((ag_rows w eq eq am_refl).mp as'))
  exact .inl (within_trans w (op_twice w ha nv av (fun va => diff (am_rev va)) as')
    (divisor_within w hv nu vu))

#print axioms op_donor_twice_back
#print axioms op_donor_sharp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
