import OPLimits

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

/-- A prime of multiplicity one contributes its successor. -/
theorem op_linear_supply (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (tk : CountMultiplicity Q e o p n e)
    (pe : IntrinsicSum Q p e b) (zb : CountDvd Q e o z b) :
    OPSupply Q e o n p z := by
  obtain ⟨i,u,scan,_⟩ := divisor_read_exists w hp.1 hp.2.1
  have bu := (an_group w).single pe (divisor_prime w hp scan).2
  exact ⟨e,p,i,u,hp,tk,rpow_one w (cd_axis w hp.1),scan,cd_move w zb am_refl bu⟩

/-- Every divisor of p(p+1)+1 contributes through a full square. -/
theorem op_square_supply (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (tk : CountMultiplicity Q e o p n d)
    (pe : IntrinsicSum Q p e x) (px : am_mul Q e o p x y)
    (ye : IntrinsicSum Q y e b) (zb : CountDvd Q e o z b) :
    OPSupply Q e o n p z := by
  obtain ⟨a,ha,pp⟩ := cd_mul w hp.1 hp.1
  have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
  obtain ⟨i,u,scan,_⟩ := divisor_read_exists w ha (aq_live w pp hp.2.1 hp.2.1)
  obtain ⟨j,v,pj,mul,ve⟩ := op_square_terms w two hp pow scan am_refl
  have yv := am_congr w px mul am_refl ((an_group w).single pe pj)
  have bu := (an_group w).single ((ag_rows w yv am_refl am_refl).mp ye) ve
  exact ⟨d,a,i,u,hp,tk,pow,scan,cd_move w zb am_refl bu⟩

/-- A contribution of three has to come from an ordinary square.
    The exceptional prime has class one but its exponent is one. -/
theorem op_contributor_of_supply (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (profile : OPShortPowers Q e o n d t q) (hp : CountPrime Q e o p)
    (pn : CountDvd Q e o p n) (pt : OPSupply Q e o n p t) :
    OPContributor Q e o n t q p := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  obtain ⟨k,a,h,b,_,tk,pow,power,tb⟩ := pt
  have pq : ¬ SameRow Q p q := by
    intro same
    have ke := tally_unique w (hit_weight w q) (multiplicity_move w tk same) profile.2.1
    have pe := residue_trans w ht.1 (residue_of_row w ht.1 ht.2.1 hp.1 same) profile.2.2.1
    have kd := (ag_rows w (am_rev ke) am_refl am_refl).mp two
    have bd := op_power_residue w hp pow power ht.1 ht.2.1 pe kd
    exact fixed_small_nonmultiple w ht.1 ht.2.1 hd (roc_live w (count_one w) two)
      ⟨e,count_one w,am_one_live w,three⟩ (residue_dvd_transport w ht.1 bd tb)
  have kd := tally_unique w (hit_weight w p) tk (profile.2.2.2.2 p hp pn pq)
  obtain ⟨x,y,pe,px,ye⟩ := op_square_terms w two hp pow power kd
  exact ⟨hp,pn,pq,(op_third_residue w two three hp.1 pe px ye).mp tb⟩

theorem op_contributes (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (profile : OPShortPowers Q e o n d t q) (first : OPContributor Q e o n t q p) :
    OPSupply Q e o n p t := by
  obtain ⟨hp,pn,pq,pe⟩ := first
  have td := profile.2.2.2.2 p hp pn pq
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨x,xe⟩ := plus p e
  obtain ⟨y,_,px⟩ := cd_mul w hp.1 (rc_succ hp.1 xe)
  obtain ⟨b,ye⟩ := plus y e
  exact op_square_supply w two hp td xe px ye ((op_third_residue w two three hp.1 xe px ye).mpr pe)

#print axioms op_linear_supply
#print axioms op_square_supply
#print axioms op_contributor_of_supply
#print axioms op_contributes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
