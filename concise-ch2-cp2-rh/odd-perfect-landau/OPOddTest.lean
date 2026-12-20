import OPReduceOdd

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

/-- The right side quantifies over a smaller odd count. Its own
    scan fixes the numerator. No reading of the reconstructed
    endpoint and no guessed completion occur in this test. -/
theorem op_odd_test (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) :
    (∃ n c s, DivisorRead Q e o n c s ∧ (¬ CountDvd Q e o d n) ∧ IntrinsicSum Q n n s) ↔
    ∃ m j u z v a g, DivisorRead Q e o m j u ∧ (¬ CountDvd Q e o d m) ∧
      IntrinsicSum Q m m z ∧ CountGCD Q e o z u v ∧ rc_count Q e o a ∧
      am_mul Q e o a v u ∧ rc_count Q e o g ∧ IntrinsicSum Q u g z ∧
      (∃ p h, CountPrime Q e o p ∧ rpow_at Q e o p l h ∧ CountDvd Q e o h a) ∧
      ∀ q, CountPrime Q e o q → CountDvd Q e o q a →
        (¬ CountDvd Q e o q z) ∧ ∃ x, am_mul Q e o q g x ∧ IntrinsicSum Q x v z := by
  constructor
  · rintro ⟨n,c,s,read,odd,perfect⟩
    obtain ⟨m,j,u,z,v,a,g,base,om,mm,gcd,ha,av,_,_,hg,_,ug,high,all⟩ :=
      op_reduce_odd w two three four read odd perfect
    exact ⟨m,j,u,z,v,a,g,base,om,mm,gcd,ha,av,hg,ug,high,all⟩
  rintro ⟨m,j,u,z,v,a,g,base,om,mm,gcd,ha,av,hg,ug,⟨p,h,hp,ph,divide⟩,all⟩
  have ht := rc_succ (rc_succ (count_one w) two) three
  have pa := cd_trans w ((multiplicity_support w hp ((multiplicity_power w hp ph p).1 am_refl)).mpr
    (roc_live w ht four)) divide
  obtain ⟨n,c,s,_,_,read,odd,perfect⟩ := op_rebuild w two base om mm gcd ha av hp pa hg ug all
  exact ⟨n,c,s,read,odd,perfect⟩

#print axioms op_odd_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
