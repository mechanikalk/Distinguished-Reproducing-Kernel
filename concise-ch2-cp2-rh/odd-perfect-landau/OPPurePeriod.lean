import OPDonorPeriod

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

/-- Apply the local alternative to every full power of the same
    endpoint. If no donor reads exactly r, a common return of
    the endpoint modulo r² survives with exponent prime to r. -/
theorem op_pure_period (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (rr : am_mul Q e o r r p)
    (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a) :
    OPExactDonor Q e o r x ∨ OPFreePeriod Q e o r p x := by
  have hp := count_mul w hr.1 hr.1 rr
  have np := aq_live w rr hr.2.1 hr.2.1
  refine row_count_descent w (fun t => ∀ i b, DivisorRead Q e o t i b → CountDvd Q e o b a →
    OPExactDonor Q e o r t ∨ OPFreePeriod Q e o r p t)
    ?_ (count_read_counts w read.2).1 c s read sa
  intro t ht ih i b scan ba
  rcases hs_row_cases w t e with te|ne
  · have re : ¬ CountDvd Q e o r e := by
      rintro ⟨y,hy,ry⟩
      exact hr.2.2.1 (factor_one w hr.1 hy ry).1
    exact .inr ⟨e,t,re,rpow_one w (cd_axis w ht),residue_of_row w hp np ht te⟩
  obtain ⟨q,hq,qt⟩ := count_prime_factor w ht scan.1 ne
  obtain ⟨j,y,m,h,g,l,u,tj,full,ym,free,power,base,_,gu⟩ := op_split_read w hq scan
  obtain ⟨hm,_,hu⟩ := count_read_counts w base.2
  obtain ⟨hy,_,hg⟩ := count_read_counts w power.2
  have ye : ¬ SameRow Q y e := fun eq =>
    free (cd_move w qt am_refl (am_congr w ym am_one_left eq am_refl))
  have ga := cd_trans w (show CountDvd Q e o g b from ⟨u,hu,gu⟩) ba
  rcases op_donor_period w two hr rd pow rr hq full power ye ga with gr|left
  · exact .inl ⟨q,j,y,h,g,hq,qt,tj,full,power,gr⟩
  have ua := cd_trans w (show CountDvd Q e o u b from ⟨g,hg,aq_comm w gu (cd_axis w hu)⟩) ba
  have my := aq_comm w ym (cd_axis w hm)
  have mt := cd_drop w hm hy scan.1 my ye
  rcases ih m hm mt l u base ua with ⟨z,v,n,f',s',hz,zm,tv,zv,other,sr⟩|right
  · have diff : ¬ SameRow Q q z := fun eq => free (cd_move w zm (am_rev eq) am_refl)
    have missing := (multiplicity_power w hq full z).2 diff
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) v).1
    exact .inl ⟨z,v,n,f',s',hz,cd_trans w zm ⟨y,hy,my⟩,tally_product w missing tv ym zero,zv,other,sr⟩
  exact .inr (op_period_pair w hr hp np ym left right)

#print axioms op_pure_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
