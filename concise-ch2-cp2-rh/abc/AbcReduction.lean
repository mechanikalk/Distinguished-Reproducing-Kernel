import AbcFourth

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

/-- The new index is chosen before seeing any of the triples. -/
theorem abc_group_index (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ l t d L m, IntrinsicSum Q k e l ∧ IntrinsicSum Q e e t ∧ IntrinsicSum Q t t d ∧
      am_mul Q e o l d L ∧ rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ IntrinsicSum Q m e L := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨t,two⟩ := plus e e
  obtain ⟨d,four⟩ := plus t t
  have ht := rc_succ (count_one w) two
  have hd := count_add w ht ht four
  have nd := fun h => roc_live w (count_one w) two
    (ro_proper w (roc_nonnegative w ht) (roc_nonnegative w ht)
      ((ag_rows w am_refl am_refl h).mp four)).1
  have hl := rc_succ hk kl
  obtain ⟨L,hL,ld⟩ := cd_mul w hl hd
  obtain ⟨m,hm,step⟩ := (rc_cases hL).resolve_left (aq_live w ld (roc_live w hk kl) nd)
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  refine ⟨l,t,d,L,m,kl,two,four,ld,hm,?_,step⟩
  intro mo
  have le := (an_group w).single ((ag_rows w mo am_refl am_refl).mp step) zero
  have one := (factor_one w hl hd (am_move w ld am_refl am_refl le)).1
  exact nk (rc_injective w kl zero one)

theorem abc_groups_tail (w : rw_marked Q e o f M D P)
    (bound : AbcGroupBound Q e o) : AbcTail Q e o := by
  intro k hk nk
  obtain ⟨l,t,d,L,m,kl,two,four,ld,hm,nm,mL⟩ := abc_group_index w hk nk
  obtain ⟨h,hh,nh,check⟩ := bound m hm nm
  refine ⟨h,hh,nh,?_⟩
  intro a b c n r j x y point kj ck rj yx
  have rl := rpow_move w rj am_refl ((an_group w).single kj kl) am_refl
  obtain ⟨s,⟨i,p,q,z,_,_,_,ga,gb,gc,ip,zq⟩,cost⟩ := abc_triple_cost w point hm mL
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨u,cm,_⟩ := abc_power w hc nc hm
  obtain ⟨v,sv,_⟩ := abc_power w cost.1 cost.2.1 (rc_succ hm mL)
  have vu := abc_group_strict w point kl ck rl yx two four ld mL cost cm sv
  obtain ⟨ha,hb,na,nb,cop,sum,_⟩ := point
  exact check a b c L s u v ha hb na nb cop sum mL ⟨i,p,q,z,ga,gb,gc,ip,zq⟩ cm sv vu

/-- The grouped height problem concerns the bounded exponents in three
    generated products. It still ranges over every positive index. -/
theorem abc_groups_iff (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcGroupBound Q e o :=
  (abc_tail_iff w).trans ⟨abc_tail_groups w,abc_groups_tail w⟩

def AbcGroupingLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ n r m l, rc_count Q e o n → (¬ SameRow Q n o) → rc_count Q e o m →
    IntrinsicSum Q m e l → AbcRadical Q e o n r →
      ∃ s, AbcBase Q e o l n s ∧ AbcGroups Q e o l n s ∧ AbcCost Q e o l n r s) ∧
  (∀ l n m s t, rc_count Q e o l → AbcBase Q e o l n s → AbcBase Q e o l m t →
    SameRow Q n m → SameRow Q s t) ∧
  (∀ a b c n r m l, AbcPoint Q e o a b c n r → rc_count Q e o m → IntrinsicSum Q m e l →
    ∃ s, AbcTripleGroups Q e o l a b c s ∧ AbcCost Q e o l n r s) ∧
  (AbcUniform Q e o ↔ AbcGroupBound Q e o)

theorem abc_grouping_laws (w : rw_marked Q e o f M D P) : AbcGroupingLaws Q e o :=
  ⟨fun _ _ _ _ => abc_group_cost w,fun _ _ _ _ _ => abc_base_unique w,
   fun _ _ _ _ _ _ _ => abc_triple_cost w,abc_groups_iff w⟩

#print axioms abc_group_index
#print axioms abc_groups_tail
#print axioms abc_groups_iff
#print axioms AbcGroupingLaws
#print axioms abc_grouping_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
