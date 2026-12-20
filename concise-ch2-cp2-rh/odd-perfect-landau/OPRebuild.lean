import OPReducedGap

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

/-- Starting from one smaller reading, every prime dividing the
    numerator must return the same gap. If the numerator has a prime
    divisor this constructs the complete odd perfect endpoint. -/
theorem op_rebuild (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (base : DivisorRead Q e o m j u) (odd : ¬ CountDvd Q e o d m)
    (mm : IntrinsicSum Q m m z) (gcd : CountGCD Q e o z u v)
    (ha : rc_count Q e o a) (av : am_mul Q e o a v u)
    (hp : CountPrime Q e o p) (pa : CountDvd Q e o p a)
    (hg : rc_count Q e o g) (ug : IntrinsicSum Q u g z)
    (all : ∀ q, CountPrime Q e o q → CountDvd Q e o q a →
      (¬ CountDvd Q e o q z) ∧ ∃ x, am_mul Q e o q g x ∧ IntrinsicSum Q x v z) :
    ∃ n c s, am_mul Q e o a m n ∧ Smaller Q e o m n ∧ DivisorRead Q e o n c s ∧
      (¬ CountDvd Q e o d n) ∧ IntrinsicSum Q n n s := by
  have hm := (count_read_counts w base.2).1
  obtain ⟨free,x,pg,xv⟩ := all p hp pa
  have fm : ¬ CountDvd Q e o p m := fun pm => free (cd_add w pm pm mm)
  have ng := op_reduced_gap w hp pa free gcd.1 av ug pg xv
  have na : ¬ SameRow Q a o := fun ao =>
    (divisor_prefix_live w hm base.2 base.1).2 ((am_zero w av).mpr (.inl ao))
  obtain ⟨k,pow⟩ := op_single_base w ha na hp pa hg ng all
  obtain ⟨n,hn,am⟩ := cd_mul w ha hm
  obtain ⟨c,s,read,_⟩ := divisor_read_exists w hn (aq_live w am na base.1)
  have on' := (op_missing_double w two hp pow hm mm am pa fm).mpr ⟨odd,free⟩
  have small := divisor_within w hm read.1 ⟨a,ha,aq_comm w am (cd_axis w hm)⟩
  have mn := (op_bound w hn hm).resolve_left (fun nm =>
    fm (cd_move w (cd_trans w pa ⟨m,hm,am⟩) am_refl (count_bound_antisymm w nm small)))
  exact ⟨n,c,s,am,mn,read,on',(op_completion w hp pow base am read mm free).mpr
    ⟨v,g,x,gcd,av,hg,ug,pg,xv⟩⟩

#print axioms op_rebuild
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
