import OPPowerResidue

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

/-- For a prime congruent to three modulo four, each power step exchanges
    the zero and unit remainders of the divisor sum. Evenness rules out one. -/
theorem op_minus_power (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : CountPrime Q e o p) (pm : CongruentCount Q e o l p t)
    (pow : rpow_at Q e o p k a) (read : DivisorRead Q e o a c s)
    (even : CountDvd Q e o d s) : CountDvd Q e o l s := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have unit := (readings_unit w).1
  have pe : ¬ CountDvd Q e o p e := by
    rintro ⟨v,hv,pv⟩
    exact hp.2.2.1 (factor_one w hp.1 hv pv).1
  have test : CountDvd Q e o l s ∨ CongruentCount Q e o l s e := by
    refine rpow_induct pow (fun _ x => ∀ j u, DivisorRead Q e o x j u →
      CountDvd Q e o l u ∨ CongruentCount Q e o l u e) ?_ ?_ c s read
    · intro _ _ _ xe _ _ base
      have ue := (divisor_read_unique w base unit xe).2
      exact .inr (residue_of_row w hl nl (count_read_counts w base.2).2.2 ue)
    intro i j x y px ih ij py _ v curr
    obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hp px p).1 am_refl)
    obtain ⟨h,u,prev,_,hu,_⟩ := divisor_read_exists w hx nx
    have ye := am_one_right w (cd_axis w (count_read_counts w curr.2).1)
    obtain ⟨r,pu,re⟩ := op_recurrence w hp (rpow_succ px ij py) pe ye py unit prev curr
    rcases ih h u prev with lu|ue
    · have lr : CountDvd Q e o l r := cd_trans w lu ⟨p,hp.1,aq_comm w pu (cd_axis w hu)⟩
      obtain ⟨m,hm,lm⟩ := lr
      exact .inr (residue_symm (residue_add_multiple w one hl nl hm lm (an_swap w re)))
    have rt := residue_mul w hl nl pm ue pu (am_one_right w (cd_axis w ht))
    have vl := residue_add_right w hl nl rt one re four
    exact .inl (residue_dvd_transport w hl (residue_symm vl) (cd_self w hl))
  rcases test with ls|se
  · exact ls
  have dl := cd_add w (cd_self w hd) (cd_self w hd) (az_rotate w three two four)
  have same := crt_restrict w hd (roc_live w one two) dl se
  obtain ⟨m,hm,dm⟩ := residue_dvd_transport w hd same even
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  exact (am_one_live w (rc_injective w two zero (factor_one w hd hm dm).1)).elim

#print axioms op_minus_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
