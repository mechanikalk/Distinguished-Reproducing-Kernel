import OPQuinForce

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

/-- Every odd multiplier containing exactly one three has an additional
    prime divisor congruent to one modulo three. -/
theorem op_quin_obstruction {F U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hf : rc_count Q e o F) (df : ¬ CountDvd Q e o d F) (ft : ¬ CountDvd Q e o t F)
    (tf : am_mul Q e o t F U)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (na : am_mul Q e o U a u) :
    ∃ r, CountPrime Q e o r ∧ CountDvd Q e o r F ∧ CongruentCount Q e o t r e := by
  have hm := (count_read_counts w base.2).1
  obtain ⟨ha,nA⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have oa : ¬ CountDvd Q e o d a := fun da => odd (cd_trans w da ⟨m,hm,am⟩)
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  have op' : ¬ CountDvd Q e o d p := fun dp => oa (cd_trans w dp pa)
  obtain ⟨h,b,first,_,hb,_⟩ := divisor_read_exists w ha nA
  have bu := (op_chain_product w hp pow free am first base read).2
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := count_prime_three w two three
  have hU := count_mul w ht.1 hf tf
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨v,_,az⟩ := cd_mul w ha (count_add w hm hm mm)
  have target := am_move w az am_refl am_refl ((an_group w).single (ag_distrib w mm am am az) perfect)
  obtain ⟨r,_,bn⟩ := cd_mul w hb hU
  have ra := am_compose w bn na bu
  have rz := (am_cancel w nA (aq_comm w ra (cd_axis w ha)) target).mpr am_refl
  have nb := am_move w (aq_comm w bn (cd_axis w hU)) am_refl am_refl rz
  have one := count_one w
  have pd : CountPrime Q e o d :=
    ⟨hd,nd,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have dt : ¬ CountDvd Q e o d t := by
    intro div
    obtain ⟨a',ha',da⟩ := cd_diff w hd one (cd_self w hd) div three
    exact pd.2.2.1 (factor_one w hd ha' da).1
  have du : ¬ CountDvd Q e o d U := fun hit => (count_euclid w pd ht.1 hf tf hit).elim dt df
  have ou : ¬ CountDvd Q e o d u := fun hit => (count_euclid w pd hU ha na hit).elim du oa
  have dm := (ri_double w two).mpr mm
  have db := (count_euclid w pd hU hb nb ⟨m,hm,dm⟩).resolve_left du
  have miss : ¬ CountDvd Q e o l b := fun lb =>
    om (op_unscale w nd hd (op_four w two three four) dm
      (cd_trans w lb ⟨U,hU,aq_comm w nb (cd_axis w hb)⟩))
  obtain ⟨L,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨_,J,hJ,nJ,_,jj⟩ := op_span_length w two three four hp op' pow first ke db miss
  obtain ⟨y,hy,yy⟩ := (op_square_read w two base om).mp ou
  rcases op_quin_class_general w two three hf ft tf hp pow first base hy yy na nb mm hJ jj ke with
    found|⟨pt,tj⟩
  · exact found
  obtain ⟨q,hq,qu,qt,qe,_⟩ := op_quin_force w two three hp op' pt pow first ke hJ nJ jj tj
    base om ou hU nb mm
  have qf := (count_euclid w hq ht.1 hf tf qu).resolve_left
    (op_distinct_free w ht hq (fun eq => qt (am_rev eq)))
  exact ⟨q,hq,qf,qe⟩

#print axioms op_quin_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
