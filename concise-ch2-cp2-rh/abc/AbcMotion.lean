import AbcReaches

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

variable {A B C : X → Prop}

/-- The images are supplied for every positive count by AbcGapLaws.
    The same choices of A, B and C apply throughout the comparisons. -/
def AbcMotionLaws (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ a b c n r A B C, AbcPoint Q e o a b c n r →
    AbcImage Q e o a A → AbcImage Q e o b B → AbcImage Q e o c C →
    (∀ s d, rc_count Q e o s → rc_count Q e o d → ∃ i j k, AbcGapProbe Q e o a b s d i j k) ∧
    (∀ s d z, rc_count Q e o s → rc_count Q e o d → am_mul Q e o s d z →
      (AbcAccept Q e o a b A B C s d ↔ CountDvd Q e o n z)) ∧
    (∀ s, rc_count Q e o s → ∃ g u t, CountGCD Q e o n s g ∧ (¬ SameRow Q g o) ∧
      rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ rc_count Q e o t ∧
      am_mul Q e o g u n ∧ am_mul Q e o g t s ∧ CountCoprime Q e o u t ∧
      AbcAcceptsImage Q e o a b A B C s u ∧
      ∀ v, rc_count Q e o v → AbcAcceptsImage Q e o a b A B C s v → SameRow Q u v) ∧
    (∀ s t x, rc_count Q e o s → rc_count Q e o t → am_mul Q e o s t x →
      (∀ d y, rc_count Q e o d → am_mul Q e o t d y →
        (AbcAccept Q e o a b A B C x d ↔ AbcAccept Q e o a b A B C s y)) ∧
      ∀ u, rc_count Q e o u → (¬ SameRow Q u o) → AbcAcceptsImage Q e o a b A B C s u →
        ∃ v, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ AbcAcceptsImage Q e o a b A B C x v ∧
          ∀ d y, rc_count Q e o d → am_mul Q e o t d y →
            (CountDvd Q e o u y ↔ CountDvd Q e o v d)) ∧
    (∀ s, rc_count Q e o s → (AbcReaches Q e o a b A B C s ↔ CountDvd Q e o r s)) ∧
    AbcReaches Q e o a b A B C r ∧
    (∀ s, rc_count Q e o s → (¬ SameRow Q s o) →
      ((AbcReaches Q e o a b A B C s ∧
        ∀ t, rc_count Q e o t → (¬ SameRow Q t o) →
          AbcReaches Q e o a b A B C t → Within Q e o s t) ↔ SameRow Q s r)) ∧
    (∀ j, rc_count Q e o j → (AbcCap Q e o n j ↔
      ∀ s x, rc_count Q e o s → rpow_at Q e o s j x →
        (AbcReaches Q e o a b A B C s ↔ AbcAccept Q e o a b A B C x e))) ∧
    ∃ l, CountLength Q e o n l ∧ rc_count Q e o l ∧
      ∀ s j x, rc_count Q e o s → Within Q e o l j → rpow_at Q e o s j x →
        (AbcReaches Q e o a b A B C s ↔ AbcAccept Q e o a b A B C x e)

theorem abc_motion_laws (w : rw_marked Q e o f M D P) : AbcMotionLaws Q e o := by
  intro a b c n r A B C point ia ib ic
  obtain ⟨_,_,hn,nn,hr,_⟩ := abc_positive w point
  obtain ⟨l,len,hl,_,all⟩ := abc_eventual_bound w hn nn point.2.2.2.2.2.2.2
  refine ⟨fun _ _ => abc_probe_total w point,fun _ _ _ => abc_accept_iff w point ia ib ic,
    fun _ => abc_accepts_image w point ia ib ic,?_,fun _ => abc_reaches_iff w point ia ib ic,
    (abc_reaches_iff w point ia ib ic hr).mpr (cd_self w hr),
    fun _ => abc_reaches_least w point ia ib ic,fun _ => abc_reaches_at w point ia ib ic,
    l,len,hl,?_⟩
  · intro s t x hs ht st
    exact ⟨fun _ _ hd => abc_accept_compose w point ia ib ic hs ht hd st,
      fun _ hu nu first => abc_accepts_step w point ia ib ic hs ht hu nu first st⟩
  intro s j x hs lj sj
  exact (abc_reaches_iff w point ia ib ic hs).trans
    ((all s j x hs lj sj).symm.trans (abc_accept_unit w point ia ib ic (abc_power_count w hs sj)).symm)

#print axioms AbcMotionLaws
#print axioms abc_motion_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
