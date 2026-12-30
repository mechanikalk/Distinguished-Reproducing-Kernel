import OPExactFreePart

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


/-- Match the prescribed root modulo g². Every small prime
    outside g divides the new input, including two. The remaining
    primes of g miss the quotient by the fixed residue modulo g². -/
theorem op_exact_free (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hg : rc_count Q e o g)
    (ng : ¬ SameRow Q g o) (odd : ¬ CountDvd Q e o d g)
    (gg : am_mul Q e o g g s) (hz : rc_count Q e o z)
    (zz : am_mul Q e o z z i) (ie : IntrinsicSum Q i e b)
    (bg : CongruentCount Q e o s b g) (hm : rc_count Q e o m) :
    ∃ a u n t, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧ Smaller Q e o m a ∧
      CountDvd Q e o d a ∧ CongruentCount Q e o s a z ∧
      am_mul Q e o a a u ∧ IntrinsicSum Q u e n ∧ rc_count Q e o t ∧
      (¬ SameRow Q t o) ∧ am_mul Q e o g t n ∧ CountCoprime Q e o t g ∧
      ∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p t := by
  have one := count_one w
  have pd : CountPrime Q e o d := ⟨rc_succ one two,roc_live w one two,fun de => am_one_live w
    (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
    fun _ _ ha hb ab => factor_two w ha hb two ab⟩
  have hs := count_mul w hg hg gg
  have ns := aq_live w gg ng ng
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,md⟩ := plus m d
  obtain ⟨a,ha,na,ka,az,all⟩ := op_match w hs ns (count_add w hm pd.1 md) hz
  have mk : Within Q e o m k := ⟨d,pd.1,md⟩
  have da := all d pd ⟨m,hm,an_swap w md⟩ (fun ds => (count_euclid w pd hg hg gg ds).elim odd odd)
  obtain ⟨u,hu,aa⟩ := cd_mul w ha ha
  obtain ⟨n,ue⟩ := plus u e
  have nb := residue_add_right w hs ns (residue_mul w hs ns az az aa zz) one ue ie
  obtain ⟨t,ht,nt,gt,cop⟩ := op_exact_free_part w hg ng gg (roc_live w hu ue)
    (residue_trans w hs nb bg)
  refine ⟨a,u,n,t,ha,na,op_limit_strict w hm ha mk ka,da,az,aa,ue,ht,nt,gt,cop,?_⟩
  intro p hp pm pt
  have miss : ¬ CountDvd Q e o p g := fun pg => hp.2.2.1 (cop p hp.1 pt pg)
  have pa := all p hp (within_trans w pm mk) (fun ps => (count_euclid w hp hg hg gg ps).elim miss miss)
  have pn := cd_trans w pt (show CountDvd Q e o t n from ⟨g,hg,aq_comm w gt (cd_axis w ht)⟩)
  exact hp.2.2.1 ((op_column_omit w ha pa aa ue).1 p hp.1 (cd_self w hp.1) pn)

#print axioms op_exact_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
