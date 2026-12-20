import OPTripleLimit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For positive i,j the gap from i+j to ij+1 is the product
    of their predecessors. Equality forces one input to be a unit. -/
theorem op_cube_limit_product (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (sum : IntrinsicSum Q i j c) (ij : am_mul Q e o i j v) (ve : IntrinsicSum Q v e u) :
    Within Q e o c u ∧ (SameRow Q c u → SameRow Q i e ∨ SameRow Q j e) := by
  have law := an_group w
  obtain ⟨a,ha,ae⟩ := (rc_cases hi).resolve_left ni
  obtain ⟨b,hb,be⟩ := (rc_cases hj).resolve_left nj
  obtain ⟨m,hm,ab⟩ := cd_mul w ha hb
  obtain ⟨t,_,ib⟩ := cd_mul w hi hb
  have mb := ad_right w law ae ab am_one_left ib
  have ti := ag_distrib w be ib (am_one_right w (cd_axis w hi)) ij
  obtain ⟨l,bi⟩ := law.reversible.toProbeSum.total b i
  have ml := az_rotate w mb bi ti
  have le := bezout_translate w be (an_swap w bi) sum
  have cm := an_swap w (az_rotate w ml le ve)
  refine ⟨⟨m,hm,cm⟩,?_⟩
  intro cu
  have mo := law.cancel cm (law.reversible.toProbeSum.zero (ra_origin w) c).2 (am_rev cu)
  rcases (am_zero w ab).mp mo with ao|bo
  · exact .inl (am_rev ((rc_add_zero w ao).mp (an_swap w ae)))
  exact .inr (am_rev ((rc_add_zero w bo).mp (an_swap w be)))

/-- Write p=1+di and q=1+dj. Since d divides x, d² divides
    x²=d²ij+d(i+j). Thus d ≤ i+j ≤ ij+1 and d³ ≤ x².
    At equality one of p,q is exactly the successor of d. -/
theorem op_cube_limit (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hp : rc_count Q e o p) (pe : ¬ SameRow Q p e)
    (hq : rc_count Q e o q) (qe : ¬ SameRow Q q e) (pq : am_mul Q e o p q b)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dx : CountDvd Q e o d x) (pd : CongruentCount Q e o d p e)
    (dd : am_mul Q e o d d r) (dr : am_mul Q e o d r s) :
    Within Q e o s a ∧ (SameRow Q a s → IntrinsicSum Q d e p ∨ IntrinsicSum Q d e q) := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have nb := roc_live w (count_mul w hx hx xx) ae
  have np : ¬ SameRow Q p o := fun po => nb ((am_zero w pq).mpr (.inl po))
  have nq : ¬ SameRow Q q o := fun qo => nb ((am_zero w pq).mpr (.inr qo))
  obtain ⟨g,hg,ge⟩ := (rc_cases hp).resolve_left np
  obtain ⟨h,hh,he⟩ := (rc_cases hq).resolve_left nq
  obtain ⟨y,hy,dy⟩ := cd_trans w dx ⟨x,hx,xx⟩
  have eb := residue_add_multiple w (count_one w) hd nd hy dy (an_swap w ae)
  have bq := residue_mul_right w hd nd pd hq pq am_one_left
  obtain ⟨i,hi,di⟩ := residue_gap_dvd w hd hg (an_swap w ge) (residue_symm pd)
  obtain ⟨j,hj,dj⟩ := residue_gap_dvd w hd hh (an_swap w he) (residue_trans w hd eb bq)
  have ng : ¬ SameRow Q g o := fun go' => pe (am_rev ((rc_add_zero w go').mp (an_swap w ge)))
  have nh : ¬ SameRow Q h o := fun ho => qe (am_rev ((rc_add_zero w ho).mp (an_swap w he)))
  have ni : ¬ SameRow Q i o := fun io => ng ((am_zero w di).mpr (.inr io))
  have nj : ¬ SameRow Q j o := fun jo => nh ((am_zero w dj).mpr (.inr jo))
  obtain ⟨c,sum⟩ := plus i j
  obtain ⟨v,hv,ij⟩ := cd_mul w hi hj
  obtain ⟨u,ve⟩ := plus v e
  obtain ⟨cu,only⟩ := op_cube_limit_product w hi ni hj nj sum ij ve
  obtain ⟨n,hn,dc⟩ := cd_mul w hd (count_add w hi hj sum)
  have gn := ag_distrib w sum di dj dc
  have nn : ¬ SameRow Q n o := fun no => ng (ro_proper w (roc_nonnegative w hg)
    (roc_nonnegative w hh) ((ag_rows w am_refl am_refl no).mp gn)).1
  obtain ⟨m,_,gh⟩ := cd_mul w hg hh
  obtain ⟨t,_,gq⟩ := cd_mul w hg hq
  have mg := ag_distrib w he gh (am_one_right w (cd_axis w hg)) gq
  have tq := ad_right w law ge gq am_one_left pq
  obtain ⟨k,th⟩ := plus t h
  have ka := rc_injective w ((rc_add_step w he th).mp tq) ae am_refl
  have mn := (ag_rows w am_refl am_refl ka).mp (az_rotate w mg gn th)
  have hr := count_mul w hd hd dd
  have rv := aq_quad w di dj dd ij gh
  have rn := cd_diff w hr hn ⟨v,hv,rv⟩ (op_pair_dvd w hd hx dx dx dd xx) mn
  have nc : ¬ SameRow Q c o := fun co => nn ((am_zero w dc).mpr (.inr co))
  have bound := divisor_within w hd nc (op_unscale w nd hd dd dc rn)
  obtain ⟨z,_,ru⟩ := cd_mul w hr (rc_succ hv ve)
  have mr := ag_distrib w ve rv (am_one_right w (cd_axis w hr)) ru
  have za := (op_shift w mr mn).mpr (divisor_within w hr nn rn)
  have rd := aq_comm w dr (cd_axis w hr)
  have sz := op_within_mul w hr (within_trans w bound cu) rd ru
  refine ⟨within_trans w sz za,?_⟩
  intro eq
  have zs := within_trans w za (show Within Q e o a s from
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩)
  have du := (am_cancel w (aq_live w dd nd nd) rd ru).mpr (count_bound_antisymm w sz zs)
  have uc := within_trans w (show Within Q e o u d from
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev du)⟩) bound
  rcases only (count_bound_antisymm w cu uc) with ie|je
  · have gd := am_congr w di (am_one_right w (cd_axis w hd)) am_refl ie
    exact .inl ((ag_rows w gd am_refl am_refl).mp ge)
  have hd' := am_congr w dj (am_one_right w (cd_axis w hd)) am_refl je
  exact .inr ((ag_rows w hd' am_refl am_refl).mp he)

#print axioms op_cube_limit_product
#print axioms op_cube_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
