import AbcGrouped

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

/-- The exact grouping statement used in the height comparison has no
    input radical, primality test, multiplicity bound or minimizing clause. -/
def AbcFactorTriple (Q : X → X → Prop) (e o l a b c s : X) : Prop :=
  ∃ i j k t, AbcGroups Q e o l a i ∧ AbcGroups Q e o l b j ∧ AbcGroups Q e o l c k ∧
    am_mul Q e o i j t ∧ am_mul Q e o t k s

def AbcGroupBound (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ m, rc_count Q e o m → (¬ SameRow Q m o) →
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ a b c l s x y, rc_count Q e o a → rc_count Q e o b → (¬ SameRow Q a o) →
        (¬ SameRow Q b o) → CountCoprime Q e o a b → IntrinsicSum Q a b c →
        IntrinsicSum Q m e l → AbcFactorTriple Q e o l a b c s →
        rpow_at Q e o c m x → rpow_at Q e o s l y → Smaller Q e o y x → Within Q e o c h

/-- Even a nonminimal grouping must retain every prime image. -/
theorem abc_groups_hits (w : rw_marked Q e o f M D P) (g : AbcGroups Q e o l n s) :
    rc_count Q e o n ∧ rc_count Q e o s ∧ (¬ SameRow Q s o) ∧
    ∀ p, CountPrime Q e o p → CountDvd Q e o p n → CountDvd Q e o p s := by
  refine g (fun _ a b => rc_count Q e o a ∧ rc_count Q e o b ∧ (¬ SameRow Q b o) ∧
    ∀ p, CountPrime Q e o p → CountDvd Q e o p a → CountDvd Q e o p b) ?_ ?_
  · intro _ a b _ ae be
    exact ⟨count_move w (count_one w) (am_rev ae),count_move w (count_one w) (am_rev be),
      fun bo => am_one_live w (am_trans (am_rev be) bo),
      fun _ _ pa => cd_move w pa am_refl (am_trans ae (am_rev be))⟩
  rintro _ _ a b c d i u ⟨ha,hb,nb,old⟩ _ hi ni iu ua ib
  have hu := abc_power_count w hi iu
  refine ⟨count_mul w hu ha ua,count_mul w hi hb ib,aq_live w ib ni nb,?_⟩
  intro p hp pc
  rcases count_euclid w hp hu ha ua pc with pu|pa
  · exact cd_trans w (abc_prime_of_power w hp hi iu pu) ⟨b,hb,ib⟩
  exact cd_trans w (old p hp pa) ⟨i,hi,aq_comm w ib (cd_axis w hb)⟩

theorem abc_group_radical (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (groups : AbcFactorTriple Q e o l a b c s) :
    rc_count Q e o s ∧ (¬ SameRow Q s o) ∧ CountDvd Q e o r s := by
  obtain ⟨i,j,k,t,gi,gj,gk,ij,tk⟩ := groups
  obtain ⟨ha,hi,ni,pi⟩ := abc_groups_hits w gi
  obtain ⟨hb,hj,nj,pj⟩ := abc_groups_hits w gj
  obtain ⟨hc,hk,nk,pk⟩ := abc_groups_hits w gk
  obtain ⟨_,_,_,_,_,_,⟨d,ab,dc⟩,rad⟩ := point
  have ht := count_mul w hi hj ij
  have hs := count_mul w ht hk tk
  refine ⟨hs,aq_live w tk (aq_live w ij ni nj) nk,(rad.2 s hs).mpr ?_⟩
  intro p hp np cover pn
  have prime := (count_image_prime w hp np).mpr cover
  exact (abc_support_product w hi hj hk ij tk prime).mpr
    (((abc_support_product w ha hb hc ab dc prime).mp pn).elim
      (fun pa => .inl (pi p prime pa))
      (fun h => .inr (h.elim (fun pb => .inl (pj p prime pb)) (fun pc => .inr (pk p prime pc)))))

theorem abc_tail_groups (w : rw_marked Q e o f M D P) (tail : AbcTail Q e o) :
    AbcGroupBound Q e o := by
  intro m hm nm
  obtain ⟨h,hh,nh,check⟩ := tail m hm nm
  refine ⟨h,hh,nh,?_⟩
  intro a b c l s x y ha hb na nb cop sum ml groups cm sl yx
  obtain ⟨t,ht,ab⟩ := cd_mul w ha hb
  obtain ⟨n,hn,tc⟩ := cd_mul w ht (count_add w ha hb sum)
  have nc := fun co => na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
    ((ag_rows w am_refl am_refl co).mp sum)).1
  obtain ⟨r,rad⟩ := abc_radical_exists w hn (aq_live w tc (aq_live w ab na nb) nc)
  have point : AbcPoint Q e o a b c n r := ⟨ha,hb,na,nb,cop,sum,⟨t,ab,tc⟩,rad⟩
  obtain ⟨hs,ns,rs⟩ := abc_group_radical w point groups
  obtain ⟨z,_,rl,_⟩ := rpow_total w (cd_axis w rad.1) (rc_succ hm ml)
  have hz := abc_power_count w rad.1 rl
  have zy := divisor_within w hz (abc_power_live w hs ns sl) (abc_dvd_power w rs rl sl)
  exact check _ _ _ _ _ _ _ _ point ml cm rl
    ((abc_order w (abc_power_count w (count_add w ha hb sum) cm) hz).resolve_left
      (fun xz => read_no_back w yx (within_trans w xz zy)))

#print axioms AbcFactorTriple
#print axioms AbcGroupBound
#print axioms abc_groups_hits
#print axioms abc_group_radical
#print axioms abc_tail_groups
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
