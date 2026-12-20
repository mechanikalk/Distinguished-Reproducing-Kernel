import OPGapCorners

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

/-- For k² = 2uv+1 and 0 < u ≤ v, reflection across u gives
    a positive distance from zero strictly below k. -/
theorem op_gap_reflection (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (hv : rc_count Q e o v) (hk : rc_count Q e o k) (bound : Within Q e o u v)
    (kk : am_mul Q e o k k i) (uv : am_mul Q e o u v j)
    (jj : IntrinsicSum Q j j l) (le : IntrinsicSum Q l e i) (uu : IntrinsicSum Q u u a) :
    ∃ b, rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ Smaller Q e o b k ∧
      (IntrinsicSum Q a b k ∨ IntrinsicSum Q k b a) := by
  have hj := count_mul w hu hv uv
  have ha := count_add w hu hu uu
  have uk : Smaller Q e o u k := by
    apply (op_bound w hk hu).resolve_left
    intro ku
    obtain ⟨s,_,ks⟩ := cd_mul w hk hu
    have ij := within_trans w (op_within_mul w hk ku kk ks)
      (op_within_mul w hu (within_trans w ku bound) (aq_comm w ks (cd_axis w hu)) uv)
    exact read_no_back w ⟨e,count_one w,am_one_live w,le⟩ (within_trans w ij ⟨j,hj,jj⟩)
  have diff : ¬ SameRow Q a k := by
    intro ak
    have hd := rc_succ (count_one w) two
    have dk : CountDvd Q e o d k := ⟨u,hu,(ri_double w two).mpr ((ag_rows w am_refl am_refl ak).mp uu)⟩
    have dl : CountDvd Q e o d l := ⟨j,hj,(ri_double w two).mpr jj⟩
    obtain ⟨r,hr,dr⟩ := cd_diff w hd (count_one w) dl (cd_trans w dk ⟨k,hk,kk⟩) le
    exact am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero
      (ra_origin w) e).1 (factor_one w hd hr dr).1)
  rcases rc_distance w ha hk with ⟨b,hb,ab|kb⟩
  · have na : ¬ SameRow Q a o := fun ao => nu (ro_proper w (roc_nonnegative w hu)
      (roc_nonnegative w hu) ((ag_rows w am_refl am_refl ao).mp uu)).1
    exact ⟨b,hb,fun bo => diff ((rc_add_zero w bo).mp ab),⟨a,ha,na,an_swap w ab⟩,.inl ab⟩
  obtain ⟨s,ub⟩ := (an_group w).reversible.toProbeSum.total u b
  obtain ⟨t,ht,_,ut⟩ := id uk
  have sa := (op_shift w (an_swap w ub) (an_swap w kb)).mpr
    (show Within Q e o u k from ⟨t,ht,ut⟩)
  have bu := (op_shift w ub uu).mp sa
  have bk := (op_bound w hk hb).resolve_left (fun back => read_no_back w uk (within_trans w back bu))
  exact ⟨b,hb,fun bo => diff (am_rev ((rc_add_zero w bo).mp kb)),bk,.inr kb⟩

#print axioms op_gap_reflection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
