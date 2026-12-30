import OPPureOrder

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

/-- Either a full block has the specified length or the
    endpoint returns with an exponent missing that length. -/
theorem op_length_rest (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (je : IntrinsicSum Q j e h) (hh : CountPrime Q e o h) :
    (∃ q, CountPrime Q e o q ∧ CountDvd Q e o q x ∧ CountMultiplicity Q e o q x j) ∨
      OPFreePeriod Q e o h r x := by
  refine row_count_descent w (fun t => ∀ i b, DivisorRead Q e o t i b → CountDvd Q e o b a →
    (∃ q, CountPrime Q e o q ∧ CountDvd Q e o q t ∧ CountMultiplicity Q e o q t j) ∨
      OPFreePeriod Q e o h r t) ?_ (count_read_counts w read.2).1 c s read sa
  intro t ht ih i b scan ba
  rcases hs_row_cases w t e with te|ne
  · have he : ¬ CountDvd Q e o h e := by
      rintro ⟨y,hy,hy'⟩
      exact hh.2.2.1 (factor_one w hh.1 hy hy').1
    exact .inr ⟨e,t,he,rpow_one w (cd_axis w ht),residue_of_row w hr.1 hr.2.1 ht te⟩
  obtain ⟨q,hq,qt⟩ := count_prime_factor w ht scan.1 ne
  obtain ⟨l,y,m,f',g,n,u,tl,full,ym,free,power,base,_,gu⟩ := op_split_read w hq scan
  obtain ⟨hm,_,hu⟩ := count_read_counts w base.2
  obtain ⟨hy,_,hg⟩ := count_read_counts w power.2
  have ye : ¬ SameRow Q y e := fun eq =>
    free (cd_move w qt am_refl (am_congr w ym am_one_left eq am_refl))
  have ga := cd_trans w (show CountDvd Q e o g b from ⟨u,hu,gu⟩) ba
  obtain ⟨v,le⟩ := (an_group w).reversible.toProbeSum.total l e
  obtain ⟨hv,⟨z,yv,ze⟩,_⟩ := op_pure_order w two hr rd pow hq full power
    ((multiplicity_support w hq tl).mp qt) ga le
  rcases cd_decide w hh.1 hv.1 with ⟨k',hk',hk⟩|miss
  · have ke := (hv.2.2.2 h k' hh.1 hk' hk).resolve_left hh.2.2.1
    have vh := am_congr w hk (am_one_right w (cd_axis w hh.1)) am_refl ke
    exact .inl ⟨q,hq,qt,tally_move w tl am_refl (rc_injective w le je vh)⟩
  have ua := cd_trans w (show CountDvd Q e o u b from ⟨g,hg,aq_comm w gu (cd_axis w hu)⟩) ba
  have my := aq_comm w ym (cd_axis w hm)
  rcases ih m hm (cd_drop w hm hy scan.1 my ye) n u base ua with ⟨p,hp,pm,tj⟩|back
  · have diff : ¬ SameRow Q q p := fun eq => free (cd_move w pm (am_rev eq) am_refl)
    have missing := (multiplicity_power w hq full p).2 diff
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) j).1
    exact .inl ⟨p,hp,cd_trans w pm ⟨y,hy,my⟩,tally_product w missing tj ym zero⟩
  exact .inr (op_period_pair w hh hr.1 hr.2.1 ym ⟨v,z,miss,yv,ze⟩ back)

#print axioms op_length_rest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
