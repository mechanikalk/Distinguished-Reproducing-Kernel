import OPQuinPart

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

/-- When p returns to one modulo three and three divides the
    half-length J, a prime in that same class must enter the
    multiplier. It divides the nonsquare factor of p^J+1. -/
theorem op_quin_force {J L U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pt : CongruentCount Q e o t p e)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e L) (hJ : rc_count Q e o J)
    (nJ : ¬ SameRow Q J o) (jj : IntrinsicSum Q J J L) (tj : CountDvd Q e o t J)
    (base : DivisorRead Q e o m i v) (om : ¬ CountDvd Q e o d m) (ov : ¬ CountDvd Q e o d v)
    (hU : rc_count Q e o U) (ub : am_mul Q e o U b z) (mm : IntrinsicSum Q m m z) :
    ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q U ∧ (¬ SameRow Q q t) ∧ CongruentCount Q e o t q e ∧
      ∃ r x g c, am_mul Q e o t r J ∧ rpow_at Q e o p r x ∧
        am_mul Q e o x x g ∧ CountDvd Q e o q c ∧
        ∀ u, IntrinsicSum Q g e u → IntrinsicSum Q c x u := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := count_prime_three w two three
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,hr,tr⟩ := tj
  have nr : ¬ SameRow Q r o := fun ro => nJ ((am_zero w tr).mpr (.inr ro))
  obtain ⟨x,_,px,_⟩ := rpow_total w (cd_axis w hp.1) hr
  have tally := (multiplicity_power w hp px p).1 am_refl
  obtain ⟨hx,nx⟩ := tally_input w tally
  obtain ⟨i',hi,ix⟩ := (rc_cases hx).resolve_left nx
  have ni : ¬ SameRow Q i' o := by
    intro io
    obtain ⟨y,hy,py⟩ := (multiplicity_support w hp tally).mpr nr
    exact hp.2.2.1 (factor_one w hp.1 hy (am_move w py am_refl am_refl
      (am_rev ((rc_add_zero w io).mp (an_swap w ix))))).1
  obtain ⟨g,hg,xx⟩ := cd_mul w hx hx
  obtain ⟨Y,_,xg⟩ := cd_mul w hx hg
  have xt := rpow_succ (rpow_succ (rpow_one w (cd_axis w hx)) two xx) three xg
  have pJ := op_iterated_power w px xt (aq_comm w tr (cd_axis w hr))
  obtain ⟨n,xn⟩ := plus x e
  obtain ⟨Z,ye⟩ := plus Y e
  obtain ⟨c,hc,_,nc,miss,⟨l,il,le⟩,test⟩ := op_quin_gap w hi ix ni xx xg xn ye
  obtain ⟨u,ge⟩ := plus g e
  have xe := op_period_raise w ht.1 ht.2.1 pt px
  obtain ⟨tc,cop⟩ := op_quin_miss w two three hx xe xx ge (test u ge) xn hc
  obtain ⟨j,hj,je⟩ := (rc_cases hJ).resolve_left nJ
  obtain ⟨y,_,pj,_⟩ := rpow_total w (cd_axis w hp.1) hj
  have hy := op_period_power_count w hp.1 pj
  obtain ⟨k',V,half,_⟩ := divisor_read_exists w hy (op_pow_live w hp.2.1 pj)
  obtain ⟨a',_,pa⟩ := cd_mul w hp.1 hy
  have py := am_move w pa am_refl am_refl (rpow_congr w (rpow_succ pj je pa) pJ am_refl am_refl)
  have vz := op_span_split w hp pow first ke jj je pj half py ye
  have zd := residue_add_right w hd nd (op_period_raise w hd nd (op_odd w two hp.1 odd) px)
    one xn two
  have dn := residue_dvd_transport w hd (residue_symm zd) (cd_self w hd)
  obtain ⟨q,hq,qc,qu⟩ := op_quin_part w two hp pj je half py ye vz hU ub mm base om ov dn hc nc cop miss
  have ne : ¬ SameRow Q q t := fun eq => tc (cd_move w qc eq am_refl)
  have qt := (op_triple_class w two three hq hi ix il le qc).resolve_left ne
  exact ⟨q,hq,qu,ne,qt,r,x,g,c,tr,px,xx,qc,test⟩

#print axioms op_quin_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
