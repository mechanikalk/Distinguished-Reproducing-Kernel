import OPDonorRatio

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

/-- If a prime r contributing to p also divides p+1, then it
    divides j+1, where the contribution is σ(r^k) = pj. -/
theorem op_donor_back (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (ha : rc_count Q e o a)
    (hb : rc_count Q e o b) (hj : rc_count Q e o j) (hp : CountPrime Q e o p)
    (pj : am_mul Q e o p j b) (pe : IntrinsicSum Q p e q)
    (rq : CountDvd Q e o r q) (le : IntrinsicSum Q l e r)
    (lb : am_mul Q e o l b x) (ra : am_mul Q e o r a y)
    (xe : IntrinsicSum Q x e y) : Within Q e o l j := by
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
  exact (op_shift w (an_swap w le) (an_swap w je)).mp
    (divisor_within w hr.1 (roc_live w hj je) rz)

/-- Put v = ji, l = r−1. In the returning case the positive
    difference lv−i is a multiple of a, and lv ≤ jv. -/
theorem op_donor_gap (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (ha : rc_count Q e o a)
    (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (hi : rc_count Q e o i) (ji : am_mul Q e o j i v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (az : CountDvd Q e o a z)
    (hl : rc_count Q e o l) (el : Smaller Q e o e l) (lj : Within Q e o l j)
    (lb : am_mul Q e o l b x) (ra : am_mul Q e o r a y)
    (xe : IntrinsicSum Q x e y) (jv : am_mul Q e o j v u) : Within Q e o a u := by
  have law := an_group w
  have rv := cd_axis w hv
  obtain ⟨n,hn,lv⟩ := cd_mul w hl hv
  have iv := divisor_within w hi nv ⟨j,hj,aq_comm w ji (cd_axis w hi)⟩
  obtain ⟨s,hs,ns,es⟩ := el
  obtain ⟨c,hc,sv⟩ := cd_mul w hs hv
  have vn : Smaller Q e o v n :=
    ⟨c,hc,aq_live w sv ns nv,ad_right w law es am_one_left sv lv⟩
  obtain ⟨g,hg,ng,ig⟩ := (op_bound w hn hi).resolve_left
    (fun ni => read_no_back w vn (within_trans w ni iv))
  obtain ⟨m,hm,pv⟩ := cd_mul w hp.1 hv
  have bi := am_compose w pj ji pv
  have mv := ad_right w law pe pv am_one_left qv
  obtain ⟨f',_,lm⟩ := cd_mul w hl hm
  have hz := count_mul w (rc_succ hp.1 pe) hv qv
  obtain ⟨t,_,lz⟩ := cd_mul w hl hz
  obtain ⟨d,_,yi⟩ := cd_mul w (count_mul w hr.1 ha ra) hi
  have fi := ad_right w law xe (am_compose w lb bi lm) am_one_left yi
  have dg := bezout_translate w ig fi (ag_distrib w mv lm lv lz)
  have ad : CountDvd Q e o a d :=
    cd_trans w ⟨r,hr.1,aq_comm w ra (cd_axis w ha)⟩ ⟨i,hi,yi⟩
  have at' := cd_trans w az ⟨l,hl,aq_comm w lz (cd_axis w hz)⟩
  have ag := cd_diff w ha hg ad at' dg
  exact within_trans w (divisor_within w ha ng ag)
    (within_trans w ⟨i,hi,an_swap w ig⟩
      (op_within_mul w hv lj (aq_comm w lv rv) (aq_comm w jv rv)))

#print axioms op_donor_back
#print axioms op_donor_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
