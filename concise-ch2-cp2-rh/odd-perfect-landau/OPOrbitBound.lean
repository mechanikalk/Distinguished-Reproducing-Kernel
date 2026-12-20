import OPOrbitEqual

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

/-- Equal offsets at zero and one give t+ur ≡ u+tr.
    Distinct starting rows then force r to return at one. -/
theorem op_orbit_close (w : rw_marked Q e o f M D P)
    (hz : CountPrime Q e o z) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (ht : rc_count Q e o t) (tz : Smaller Q e o t z) (hu : rc_count Q e o u)
    (uz : Smaller Q e o u z) (diff : ¬ SameRow Q t u)
    (first : OPOrbitOffset Q e o r z t u o x) (second : OPOrbitOffset Q e o r z t u e y)
    (xy : SameRow Q x y) : CongruentCount Q e o z r e := by
  obtain ⟨_,a,b,ta,ub,off⟩ := first
  obtain ⟨_,c,d,tc,ud,h,yd,ch⟩ := second
  have same : OPBalanceGrid Q z c d x := ⟨h,(ag_rows w xy am_refl am_refl).mpr yd,ch⟩
  obtain ⟨s,ad,cb⟩ := op_balance_grid_swap w off same
  have to' : OPOrbitRow Q e o r z t o t := ⟨ht,tz,e,t,rpow_zero (cd_axis w hr),
    am_one_right w (cd_axis w ht),residue_refl w ht hz.1 hz.2.1⟩
  have uo : OPOrbitRow Q e o r z u o u := ⟨hu,uz,e,u,rpow_zero (cd_axis w hr),
    am_one_right w (cd_axis w hu),residue_refl w hu hz.1 hz.2.1⟩
  have td := (ag_rows w (op_orbit_single w hz ta to' am_refl) am_refl am_refl).mp ad
  have uc := (ag_rows w (op_orbit_single w hz ub uo am_refl) am_refl am_refl).mp (an_swap w cb)
  obtain ⟨_,_,i,p,ri,ti,cp⟩ := tc
  obtain ⟨_,_,j,q,rj,uj,dq⟩ := ud
  have re := rpow_one w (cd_axis w hr)
  have tr := am_move w ti am_refl (rpow_congr w ri re am_refl am_refl) am_refl
  have ur := am_move w uj am_refl (rpow_congr w rj re am_refl am_refl) am_refl
  obtain ⟨v,tq⟩ := (an_group w).reversible.toProbeSum.total t q
  obtain ⟨k,up⟩ := (an_group w).reversible.toProbeSum.total u p
  have vs := residue_add_right w hz.1 hz.2.1 (residue_symm dq) ht (an_swap w tq) (an_swap w td)
  have sk := residue_add_right w hz.1 hz.2.1 cp hu (an_swap w uc) (an_swap w up)
  exact op_orbit_cancel w hz hr nr ht tz hu uz diff tr ur tq up (residue_trans w hz.1 vs sk)

/-- The two return laws confine the prime modulus to the
    bound 4^a unless r is already the unit. -/
theorem op_orbit_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e m) (three : IntrinsicSum Q m e n) (four : IntrinsicSum Q n e l)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (hz : CountPrime Q e o z)
    (rg : rpow_at Q e o r g b) (rb : IntrinsicSum Q r b c) (cm : CongruentCount Q e o z c m)
    (na : ¬ SameRow Q a o) (ra : rpow_at Q e o r a p)
    (pe : CongruentCount Q e o z p e) (la : rpow_at Q e o l a h)
    (ne : ¬ CongruentCount Q e o z r e) : Within Q e o z h := by
  have hn := rc_succ (rc_succ (count_one w) two) three
  have hl := rc_succ hn four
  apply (op_bound w hz.1 (op_period_power_count w hl la)).resolve_right
  intro hz'
  obtain ⟨t,u,ht,tz,hu,uz,diff,same⟩ :=
    op_orbit_match w hl (roc_live w hn four) hr hz na ra pe la hz'
  obtain ⟨x,first⟩ := op_offset_exists w hr hz ht hu (rc_null am_refl)
  obtain ⟨y,second⟩ := op_offset_exists w hr hz ht hu (count_one w)
  have xy := op_orbit_equal w two three four hr hz rg rb cm ht hu same na ra pe first second
  exact ne (op_orbit_close w hz hr nr ht tz hu uz diff first second xy)

#print axioms op_orbit_close
#print axioms op_orbit_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
