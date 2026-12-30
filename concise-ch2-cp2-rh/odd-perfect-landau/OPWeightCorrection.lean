import OPWeightScan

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

/-- Multiplicativity forces both the block reading and the
    remaining reading to divide the same original power. -/
theorem op_block_power (w : rw_marked Q e o f M D P)
    (block : OPFullBlock Q e o x m q j b) (read : DivisorRead Q e o x c s)
    (sa : CountDvd Q e o s a) :
    CountDvd Q e o b a ∧ ∃ l v, DivisorRead Q e o m l v ∧ CountDvd Q e o v a := by
  obtain ⟨hq,_,hm,free,y,h,full,power,ym⟩ := block
  have nm : ¬ SameRow Q m o := fun mo => read.1 ((am_zero w ym).mpr (.inr mo))
  obtain ⟨l,v,base,_,hv,_⟩ := divisor_read_exists w hm nm
  have hb := (count_read_counts w power.2).2.2
  have bv := (op_chain_product w hq full free ym power base read).2
  exact ⟨cd_trans w ⟨v,hv,bv⟩ sa,l,v,base,cd_trans w ⟨b,hb,aq_comm w bv (cd_axis w hv)⟩ sa⟩

/-- Whatever order was used, the resulting d and u have
    a common scale l for which x^(d·l) ≡ 1+r·u·l modulo r². -/
theorem op_weight_correction (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e i) (hr : CountPrime Q e o r) (ri : ¬ CountDvd Q e o r i)
    (pow : rpow_at Q e o r k a) (rr : am_mul Q e o r r t)
    (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (scan : OPWeightScan Q e o r x d u) :
    OPScaledCorrection Q e o r t x d u := by
  refine scan (fun z g v => ∀ h p, DivisorRead Q e o z h p → CountDvd Q e o p a →
    OPScaledCorrection Q e o r t z g v) ?_ ?_ ?_ c s read sa
  · intro z ze h p whole _
    have one := count_one w
    have re : ¬ CountDvd Q e o r e := by
      rintro ⟨b,hb,rb⟩
      exact hr.2.2.1 (factor_one w hr.1 hb rb).1
    have hz := (count_read_counts w whole.2).1
    have back := residue_of_row w (count_mul w hr.1 hr.1 rr)
      (aq_live w rr hr.2.1 hr.2.1) hz ze
    exact ⟨one,re,rc_null am_refl,e,e,o,one,re,am_one_left,am_zero_left,
      rc_null am_refl,z,o,e,rpow_one w (cd_axis w hz),am_zero_right w (cd_axis w hr.1),
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2,back⟩
  · intro z m q j b g v block miss ih h p whole pa
    obtain ⟨ba,l,f',base,fa⟩ := op_block_power w block whole pa
    obtain ⟨hq,nj,_,_,y,h',full,power,ym⟩ := block
    have qy := (multiplicity_support w hq ((multiplicity_power w hq full q).1 am_refl)).mpr nj
    have ye : ¬ SameRow Q y e := by
      intro eq
      obtain ⟨b',hb',qb⟩ := cd_move w qy am_refl eq
      exact hq.2.2.1 (factor_one w hq.1 hb' qb).1
    have back := (op_donor_period w two hr ri pow rr hq full power ye ba).resolve_left miss
    exact op_correction_skip w hr rr ym back (ih l f' base fa)
  intro z m q j b g v l h f' i' n p s' block br ih hl le je jl hg ag hv np c' u' whole ua
  obtain ⟨ba,l',b',base,ba'⟩ := op_block_power w block whole ua
  obtain ⟨hq,_,_,_,y,h',full,power,ym⟩ := block
  have rh := op_donor_length_free w two hr ri pow hq full power je ba
  have part := op_correction_donor w hr rr hq full power br hl le je jl
  exact op_correction_add w hr rr ym (rc_succ (rpow_count full) je) rh part
    (ih l' b' base ba') hg ag hv np

#print axioms op_block_power
#print axioms op_weight_correction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
