import OPAllPairs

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

/-- The full power and its complement inherit their actual scans from
    the given endpoint. Both quotient rows and both readings exist. -/
theorem op_split_read (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (read : DivisorRead Q e o n c s) :
    ∃ k a m h b j u, CountMultiplicity Q e o p n k ∧ rpow_at Q e o p k a ∧
      am_mul Q e o a m n ∧ (¬ CountDvd Q e o p m) ∧ DivisorRead Q e o a h b ∧
      DivisorRead Q e o m j u ∧ (¬ CountDvd Q e o p b) ∧ am_mul Q e o b u s := by
  obtain ⟨k,a,m,tk,pow,hm,nm,am,free⟩ := op_strip w hp (count_read_counts w read.2).1 read.1
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨h,b,power,_⟩ := divisor_read_exists w ha na
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  exact ⟨k,a,m,h,b,j,u,tk,pow,am,free,power,base,op_chain_product w hp pow free am power base read⟩

/-- At an odd endpoint an even reading comes from some prime with odd
    multiplicity. Search the smaller cofactor when the first chain misses. -/
theorem op_even_source (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (even : CountDvd Q e o d s) :
    ∃ p k, CountPrime Q e o p ∧ CountMultiplicity Q e o p n k ∧ ¬ CountDvd Q e o d k := by
  have hd := rc_succ (count_one w) two
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two (zero e).1 de),
      fun _ _ hr hs => factor_two w hr hs two⟩
  refine row_count_descent w (fun x => ∀ i r, DivisorRead Q e o x i r →
    (¬ CountDvd Q e o d x) → CountDvd Q e o d r →
    ∃ p k, CountPrime Q e o p ∧ CountMultiplicity Q e o p x k ∧ ¬ CountDvd Q e o d k)
    ?_ (count_read_counts w read.2).1 c s read odd even
  intro x hx ih i r scan ox dr
  have ne : ¬ SameRow Q x e := by
    intro xe
    have re := (divisor_read_unique w scan (readings_unit w).1 xe).2
    obtain ⟨u,hu,du⟩ := cd_move w dr am_refl re
    exact pd.2.2.1 (factor_one w hd hu du).1
  obtain ⟨p,hp,px⟩ := count_prime_factor w hx scan.1 ne
  obtain ⟨k,a,m,h,b,j,u,tk,pow,am,free,power,base,_,bu⟩ := op_split_read w hp scan
  have hb := (count_read_counts w power.2).2.2
  have hu := (count_read_counts w base.2).2.2
  rcases count_euclid w pd hb hu bu dr with db|du
  · have op' : ¬ CountDvd Q e o d p := fun dp => ox (cd_trans w dp px)
    exact ⟨p,k,hp,tk,(op_power_parity w two hp op' pow power).mp db⟩
  have hm := (count_read_counts w base.2).1
  have ha := (count_read_counts w power.2).1
  have nae : ¬ SameRow Q a e := by
    intro ae
    have xm := am_congr w am am_one_left ae am_refl
    exact free (cd_move w px am_refl xm)
  have drop := cd_drop w hm ha scan.1 (aq_comm w am (cd_axis w hm)) nae
  have om : ¬ CountDvd Q e o d m := fun dm =>
    ox (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  obtain ⟨q,l,hq,tl,ol⟩ := ih m hm drop j u base om du
  have qm := (multiplicity_support w hq tl).mpr (fun lo => ol (cd_zero w hd lo))
  have pq : ¬ SameRow Q p q := fun same => free (cd_move w qm (am_rev same) am_refl)
  have missing := (multiplicity_power w hp pow q).2 pq
  exact ⟨q,l,hq,tally_product w missing tl am (zero l).1,ol⟩

#print axioms op_split_read
#print axioms op_even_source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
