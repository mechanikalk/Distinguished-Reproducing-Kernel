import OPPrimeCubic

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

/-- Splitting x²+1 at a factor in the unit class modulo d forces
    both factors to have the form 1+di, 1+dj. When x=dt the same
    positive count s satisfies i+j=sd and ij+s=t². -/
theorem op_class_pair (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hp : rc_count Q e o p) (pe : ¬ SameRow Q p e)
    (hq : rc_count Q e o q) (qe : ¬ SameRow Q q e) (pq : am_mul Q e o p q b)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ht : rc_count Q e o t) (dt : am_mul Q e o d t x) (tt : am_mul Q e o t t u)
    (pd : CongruentCount Q e o d p e) :
    ∃ i j s c v, rc_count Q e o i ∧ (¬ SameRow Q i o) ∧
      rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ rc_count Q e o s ∧ (¬ SameRow Q s o) ∧
      IntrinsicSum Q i j c ∧ am_mul Q e o s d c ∧ am_mul Q e o i j v ∧ IntrinsicSum Q v s u := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have nb := roc_live w (count_mul w hx hx xx) ae
  have np : ¬ SameRow Q p o := fun po => nb ((am_zero w pq).mpr (.inl po))
  have nq : ¬ SameRow Q q o := fun qo => nb ((am_zero w pq).mpr (.inr qo))
  obtain ⟨g,hg,ge⟩ := (rc_cases hp).resolve_left np
  obtain ⟨h,hh,he⟩ := (rc_cases hq).resolve_left nq
  obtain ⟨y,hy,dy⟩ := cd_trans w (show CountDvd Q e o d x from ⟨t,ht,dt⟩) ⟨x,hx,xx⟩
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
  obtain ⟨n,hn,dc⟩ := cd_mul w hd (count_add w hi hj sum)
  have gn := ag_distrib w sum di dj dc
  have nn : ¬ SameRow Q n o := fun no => ng (ro_proper w (roc_nonnegative w hg)
    (roc_nonnegative w hh) ((ag_rows w am_refl am_refl no).mp gn)).1
  obtain ⟨m,_,gh⟩ := cd_mul w hg hh
  obtain ⟨l,_,gq⟩ := cd_mul w hg hq
  have mg := ag_distrib w he gh (am_one_right w (cd_axis w hg)) gq
  have lq := ad_right w law ge gq am_one_left pq
  obtain ⟨k,lh⟩ := plus l h
  have ka := rc_injective w ((rc_add_step w he lh).mp lq) ae am_refl
  have mn := (ag_rows w am_refl am_refl ka).mp (az_rotate w mg gn lh)
  obtain ⟨r,hr,dd⟩ := cd_mul w hd hd
  have rv := aq_quad w di dj dd ij gh
  have ru := aq_quad w dt dt dd tt xx
  obtain ⟨s,hs,rs⟩ := cd_diff w hr hn ⟨v,hv,rv⟩ ⟨u,count_mul w ht ht tt,ru⟩ mn
  have ns : ¬ SameRow Q s o := fun so => nn ((am_zero w rs).mpr (.inr so))
  obtain ⟨z,_,ds⟩ := cd_mul w hd hs
  have zc := (am_cancel w nd (op_reassociate w dd ds rs) dc).mpr am_refl
  have sd := am_move w (aq_comm w ds (cd_axis w hs)) am_refl am_refl zc
  obtain ⟨j',vs⟩ := plus v s
  obtain ⟨q',_,prod⟩ := cd_mul w hr (count_add w hv hs vs)
  have eq := (am_cancel w (aq_live w dd nd nd) prod ru).mpr (law.single (ag_distrib w vs rv rs prod) mn)
  exact ⟨i,j,s,c,v,hi,ni,hj,nj,hs,ns,sum,sd,ij,(ag_rows w am_refl am_refl eq).mp vs⟩

#print axioms op_class_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
