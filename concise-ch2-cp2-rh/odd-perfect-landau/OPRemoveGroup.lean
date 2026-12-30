import OPFourPrimes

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

/-- Test the prime powers of one side of a coprime split at their
    actual multiplicities. If each fails to supply q, the other
    reading must supply the entire power of q in the endpoint. -/
theorem op_remove_group (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (cop : CountCoprime Q e o a b) (ab : am_mul Q e o a b n)
    (first : DivisorRead Q e o a i u) (second : DivisorRead Q e o b h v)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (tj : CountMultiplicity Q e o q n j) (pow : rpow_at Q e o q j r)
    (test : ∀ p k, CountPrime Q e o p → CountDvd Q e o p a → CountMultiplicity Q e o p a k →
      SameRow Q p q ∨
      (∃ x y, am_mul Q e o p p x ∧ IntrinsicSum Q x e y ∧ CountDvd Q e o q y) ∨
      (∃ y, IntrinsicSum Q p e y ∧ CountDvd Q e o q y ∧ CountDvd Q e o d k) ∨
      (CongruentCount Q e o q p e ∧ ∃ y, IntrinsicSum Q k e y ∧ ¬ CountDvd Q e o q y)) :
    CountDvd Q e o r v := by
  apply (op_power_balance w two cop ab first second read perfect hq oq tj pow).mpr
  intro qu
  obtain ⟨p,k,m,g,z,hp,pa,pq,tk,pm,power,qz⟩ := op_donor w first hq qu
  have hd := rc_succ (count_one w) two
  rcases (test p k hp pa tk).resolve_left pq with ⟨x,y,pp,xe,qy⟩|⟨y,py,qy,dk⟩|⟨pe,y,ky,miss⟩
  · have pn := cd_trans w pa (show CountDvd Q e o a n from ⟨b,(count_read_counts w second.2).1,ab⟩)
    have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
    have lz := op_turn_four w two three four hp op' hq oq pp xe qy pm power qz
    have lu := op_donor_return w first hp tk pm power lz
    have uv := op_coprime_product w cop ab first second read
    have ls := cd_trans w lu (show CountDvd Q e o u s from ⟨v,(count_read_counts w second.2).2.2,uv⟩)
    obtain ⟨y,_,dy⟩ := cd_mul w hd (count_read_counts w read.2).1
    have ys := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dy) perfect
    exact odd (op_unscale w (roc_live w (count_one w) two) hd (op_four w two three four)
      (am_move w dy am_refl am_refl ys) ls)
  · obtain ⟨x,kx⟩ := (an_group w).reversible.toProbeSum.total k e
    have dx := (op_minus_hit w two hp hq oq py qy pm power kx).mp qz
    obtain ⟨i,hi,di⟩ := cd_diff w hd (count_one w) dk dx kx
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hi di).1)
  obtain ⟨x,_,px⟩ := cd_mul w hp.1 (count_read_counts w power.2).1
  exact miss (((op_power_hit w hp hq pm power px ky).2 pe).mp qz)

#print axioms op_remove_group
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
