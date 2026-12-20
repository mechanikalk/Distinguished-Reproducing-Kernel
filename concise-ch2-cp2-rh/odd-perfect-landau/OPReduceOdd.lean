import OPRebuild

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

/-- Remove a full prime power with exponent at least four.
    All remaining tests use the smaller scan, its double, and their gcd. -/
theorem op_reduce_odd (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) :
    ∃ m j u z v a g, DivisorRead Q e o m j u ∧ (¬ CountDvd Q e o d m) ∧
      IntrinsicSum Q m m z ∧ CountGCD Q e o z u v ∧ rc_count Q e o a ∧
      am_mul Q e o a v u ∧ am_mul Q e o a m n ∧ Smaller Q e o m n ∧
      rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ IntrinsicSum Q u g z ∧
      (∃ p h, CountPrime Q e o p ∧ rpow_at Q e o p l h ∧ CountDvd Q e o h a) ∧
      ∀ q, CountPrime Q e o q → CountDvd Q e o q a →
        (¬ CountDvd Q e o q z) ∧ ∃ x, am_mul Q e o q g x ∧ IntrinsicSum Q x v z := by
  obtain ⟨p,h,hp,ph,hn⟩ := op_fourth w two three four read odd perfect
  obtain ⟨k,a,m,tk,pow,hm,nm,am,free⟩ := op_strip w hp (count_read_counts w read.2).1 read.1
  have ta := (multiplicity_power w hp pow p).1 am_refl
  have ha := (tally_input w ta).1
  have divide := (multiplicity_power_test w hp ta ph).mpr ((multiplicity_power_test w hp tk ph).mp hn)
  have ht := rc_succ (rc_succ (count_one w) two) three
  have pa := cd_trans w ((multiplicity_support w hp ((multiplicity_power w hp ph p).1 am_refl)).mpr
    (roc_live w ht four)) divide
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨om,fz⟩ := (op_missing_double w two hp pow hm mm am pa free).mp odd
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  obtain ⟨v,g,x,gcd,av,hg,ug,pg,xv⟩ := (op_completion w hp pow base am read mm fz).mp perfect
  have ng := op_reduced_gap w hp pa fz gcd.1 av ug pg xv
  have small := divisor_within w hm read.1 ⟨a,ha,aq_comm w am (cd_axis w hm)⟩
  have mn := (op_bound w (count_read_counts w read.2).1 hm).resolve_left (fun back =>
    free (cd_move w (cd_trans w pa ⟨m,hm,am⟩) am_refl (count_bound_antisymm w back small)))
  exact ⟨m,j,u,z,v,a,g,base,om,mm,gcd,ha,av,am,mn,hg,ng,ug,⟨p,h,hp,ph,divide⟩,
    op_collect_gaps w hp pow fz pg xv⟩

#print axioms op_reduce_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
