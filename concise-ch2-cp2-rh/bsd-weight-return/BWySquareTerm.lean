import BMoPow
import BDsHigh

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

/-- At each count k < p ≤ n charge v divided by the product of p and its predecessor.
    Entries outside this interval vanish. -/
def BWySquareTerm (Q : X → X → Prop) (e o n k v p u : X) : Prop :=
  rc_count Q e o u ∧
    ((Within Q e o p k ∨ Smaller Q e o n p) → SameRow Q u o) ∧
    (Smaller Q e o k p → Within Q e o p n →
      ∀ a d, IntrinsicSum Q a e p → am_mul Q e o a p d → am_mul Q e o d u v)

theorem bwy_square_prev (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (kp : Smaller Q e o k p) (ap : IntrinsicSum Q a e p) :
    Within Q e o k a ∧ ¬ SameRow Q a o := by
  obtain ⟨t,ht,nt,kt⟩ := kp
  have ka := bqh_back w ap ⟨t,ht,kt⟩ (fun eq => read_no_back w ⟨t,ht,nt,kt⟩
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
  refine ⟨ka,?_⟩
  obtain ⟨r,hr,kr⟩ := ka
  exact fun ao => nk (ro_proper w (roc_nonnegative w hk) (roc_nonnegative w hr)
    ((ag_rows w am_refl am_refl ao).mp kr)).1

/-- The covering count supplies every denominator at once. Changing
    either the predecessor or the product representative has no effect. -/
theorem bwy_square_data (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (nn : am_mul Q e o n n m) (cover : BACovers Q e o m l)
    (lv : CountDvd Q e o l v) : BOData Q e o (BWySquareTerm Q e o n k v) := by
  refine ⟨?_,fun _ _ _ _ hit => .inl hit.1,?_⟩
  · intro p hp np
    rcases bds_bound w (.inl hp) hk with kp|pk
    · rcases bds_bound w (.inl hp) hn with high|pn
      · exact ⟨o,rc_null am_refl,fun _ => am_refl,fun _ le => (read_no_back w high le).elim⟩
      obtain ⟨a,ha,ap⟩ := (rc_cases hp).resolve_left np
      obtain ⟨d,hd,prod⟩ := cd_mul w ha hp
      have na := (bwy_square_prev w hk nk kp ap).2
      have an := within_trans w ⟨e,count_one w,ap⟩ pn
      have dm := bmo_mul w ha hn an pn prod nn
      obtain ⟨u,hu,du⟩ := cd_trans w (cover d hd (aq_live w prod na np) dm) lv
      refine ⟨u,hu,?_,?_⟩
      · rintro (low|high)
        · exact (read_no_back w kp low).elim
        exact (read_no_back w high pn).elim
      intro _ _ b t bp bt
      exact am_move w du (am_congr w prod bt (rc_injective w ap bp am_refl) am_refl)
        am_refl am_refl
    exact ⟨o,rc_null am_refl,fun _ => am_refl,fun lt => (read_no_back w lt pk).elim⟩
  intro p r u x hp np pr first second
  have up : Within Q e o p r := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr pr⟩
  have back : Within Q e o r p := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev pr)⟩
  rcases bds_bound w (.inl hp) hk with kp|pk
  · rcases bds_bound w (.inl hp) hn with high|pn
    · exact am_trans (first.2.1 (.inr high)) (am_rev (second.2.1 (.inr (bh_up w high up))))
    obtain ⟨a,ha,ap⟩ := (rc_cases hp).resolve_left np
    obtain ⟨d,_,prod⟩ := cd_mul w ha hp
    have nd := aq_live w prod (bwy_square_prev w hk nk kp ap).2 np
    have du := first.2.2 kp pn a d ap prod
    have dx := second.2.2 (bh_up w kp up) (within_trans w back pn) a d
      ((ag_rows w am_refl am_refl pr).mp ap) (am_move w prod am_refl pr am_refl)
    exact (am_cancel w nd du dx).mpr am_refl
  exact am_trans (first.2.1 (.inl pk)) (am_rev (second.2.1 (.inl (within_trans w back pk))))

#print axioms BWySquareTerm
#print axioms bwy_square_prev
#print axioms bwy_square_data
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
