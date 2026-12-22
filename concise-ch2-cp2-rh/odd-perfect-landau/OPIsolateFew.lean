import OPIsolateStep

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


/-- The initial comparison uses u=2, v=1 and zero excess. The
    bound depends only on the number of distinct prime rows. -/
theorem op_isolate_few (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hk : rc_count Q e o k) :
    ∃ L, rc_count Q e o L ∧ (¬ SameRow Q L o) ∧
      ∀ n c s, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
        OPFew Q e o n k → Within Q e o n L := by
  have hd := rc_succ (count_one w) two
  obtain ⟨L,cut⟩ := op_isolate_step w two three four hk hd
  refine ⟨L,cut.1,cut.2.1,?_⟩
  intro n c s read odd perfect few
  have hn := (count_read_counts w read.2).1
  have dn := (ri_double w two).mpr perfect
  have miss : ¬ CountDvd Q e o l s := fun ls => odd
    (op_unscale w (roc_live w (count_one w) two) hd (op_four w two three four) dn ls)
  obtain ⟨y,_,lo⟩ := cd_mul w cut.1 (rc_null (show SameRow Q o o from am_refl))
  have yo := (am_zero w lo).mpr (.inr am_refl)
  exact cut.2.2 n c s read odd few ⟨d,e,s,s,o,y,hd,
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩,cd_self w hd,
    count_one w,am_one_live w,dn,am_one_left,miss,rc_null am_refl,
    (rc_add_zero w am_refl).mpr am_refl,lo,
    ⟨n,hn,read.1,an_swap w ((rc_add_zero w yo).mpr am_refl)⟩,.inl am_refl⟩

/-- Beyond this bound the scan exhibits k+1 distinct prime
    factors. This is conditional on odd perfection throughout. -/
theorem op_isolate_many (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hk : rc_count Q e o k) :
    ∃ L, rc_count Q e o L ∧ ∀ n c s j, DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o L n →
      IntrinsicSum Q k e j → ∃ S y, OPRowProduct Q e o S j y ∧
        ∀ p, S p → CountPrime Q e o p ∧ CountDvd Q e o p n := by
  obtain ⟨L,hL,_,cap⟩ := op_isolate_few w two three four hk
  refine ⟨L,hL,?_⟩
  intro n c s j read odd perfect high kj
  exact (op_tail_cases w read hk kj).resolve_left fun few =>
    read_no_back w high (cap n c s read odd perfect few)

#print axioms op_isolate_few
#print axioms op_isolate_many
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
