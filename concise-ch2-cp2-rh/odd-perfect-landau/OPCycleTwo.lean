import OPWeightMiss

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

/-- The whole power of q in x has divisor sum r. -/
def OPExactAt (Q : X → X → Prop) (e o r x q : X) : Prop :=
  CountPrime Q e o q ∧ CountDvd Q e o q x ∧
    ∃ j y h b, CountMultiplicity Q e o q x j ∧ rpow_at Q e o q j y ∧
      DivisorRead Q e o y h b ∧ SameRow Q b r

/-- There are two different prime bases with this exact reading. -/
def OPTwoDonors (Q : X → X → Prop) (e o r x : X) : Prop :=
  ∃ q z, OPExactAt Q e o r x q ∧ OPExactAt Q e o r x z ∧ ¬ SameRow Q q z

/-- Remove a full donor. Its complement has another exact donor,
    since a free period would force the impossible weight equality. -/
theorem op_cycle_two (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (first : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (second : DivisorRead Q e o x c u) (ua : SameRow Q u a)
    (pe : IntrinsicSum Q p e n) (xx : IntrinsicSum Q x x n)
    (odd : ¬ CountDvd Q e o d x) : OPTwoDonors Q e o r x := by
  obtain ⟨q,j',y',i',v',hq,qx,tj',full',scan',vr'⟩ :=
    op_cycle_donor w two hr rd pow first hp bp second ua pe xx
  obtain ⟨j,y,m,i,v,l,z,tj,full,ym,free,scan,base,_,vz⟩ := op_split_read w hq second
  have jj := tally_unique w (hit_weight w q) tj tj'
  have vr := am_trans (divisor_read_unique w scan scan' (rpow_congr w full full' am_refl jj)).2 vr'
  obtain ⟨hm,_,hz⟩ := count_read_counts w base.2
  obtain ⟨hy,_,hv⟩ := count_read_counts w scan.2
  have zu : CountDvd Q e o z u := ⟨v,hv,aq_comm w vz (cd_axis w hz)⟩
  obtain ⟨t,_,rr⟩ := cd_mul w hr.1 hr.1
  rcases op_pure_period w two hr rd pow rr base (cd_move w zu am_refl ua) with
      ⟨g,j'',y'',i'',v'',hg,gm,tg,full'',scan'',vr''⟩|period
  · have diff : ¬ SameRow Q q g := fun eq => free (cd_move w gm (am_rev eq) am_refl)
    have missing := (multiplicity_power w hq full g).2 diff
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) j'').1
    have gx := cd_trans w gm ⟨y,hy,aq_comm w ym (cd_axis w hm)⟩
    exact ⟨q,g,⟨hq,qx,j,y,i,v,tj,full,scan,vr⟩,
      ⟨hg,gx,j'',y'',i'',v'',tally_product w missing tg ym zero,full'',scan'',vr''⟩,diff⟩
  have one := count_one w
  have hd := rc_succ one two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w one two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  have diff : ¬ SameRow Q r d := fun eq => rd (cd_move w (cd_self w hr.1) am_refl eq)
  have oa : ¬ CountDvd Q e o d a := fun da =>
    (multiplicity_support w pd ((multiplicity_power w hr pow d).2 diff)).mp da am_refl
  have dj := (cd_decide w hd (rpow_count full)).resolve_right
    (fun miss => oa (cd_move w (op_supplies w two second odd hq tj miss) am_refl ua))
  have bound := divisor_within w hd ((multiplicity_support w hq tj).mp qx) dj
  obtain ⟨g,s,l',hg,rg,eg,hs,se,rs,gg⟩ := op_cycle_coefficient w two hr rd pow first hp bp
    (count_read_counts w second.2).1 second.1 pe xx
  exact (op_weight_miss w two hr rr hg rg eg hs se rs gg hq (fun hit => odd (cd_trans w hit qx))
    bound full scan vr hm ym period).elim

#print axioms OPExactAt
#print axioms OPTwoDonors
#print axioms op_cycle_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
