import RHSinglePhase


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- Split an arbitrary internal count into an even or an odd count. -/
theorem single_count (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m) :
    (∃ r, rc_count Q e o r ∧ IntrinsicSum Q r r m) ∨
    (∃ r t, rc_count Q e o r ∧ IntrinsicSum Q r r t ∧ IntrinsicSum Q t e m) := by
  refine rc_induct hm (fun m => (∃ r, rc_count Q e o r ∧ IntrinsicSum Q r r m) ∨
    (∃ r t, rc_count Q e o r ∧ IntrinsicSum Q r r t ∧ IntrinsicSum Q t e m)) ?_ ?_
  · intro v vo
    exact .inl ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev vo)⟩
  intro a b _ ih step
  rcases ih with ⟨r,hr,rr⟩|⟨r,t,hr,rr,ta⟩
  · exact .inr ⟨r,a,hr,rr,step⟩
  obtain ⟨s,rs⟩ := (an_group w).reversible.toProbeSum.total r e
  have ra := (rc_add_step w rs rr).mpr ta
  exact .inl ⟨s,rc_succ hr rs,(rc_add_step w rs (an_swap w ra)).mpr step⟩

/-- Products of the signed minors at every internal rank.
    The even and odd cases are distinguished in both directions. -/
theorem single_parity (w : rw_marked Q e o f M D P)
    (neg : IntrinsicSum Q e n o) (hm : rc_count Q e o m) :
    ¬ SameRow Q n e ∧ rpow_at Q e o e m e ∧
    (rpow_at Q e o n m e ↔ (∃ r, rc_count Q e o r ∧ IntrinsicSum Q r r m)) ∧
    (rpow_at Q e o n m n ↔ (∃ r t, rc_count Q e o r ∧ IntrinsicSum Q r r t ∧ IntrinsicSum Q t e m)) := by
  have ne (h : SameRow Q n e) : False :=
    roc_live w (count_one w) ((ag_rows w am_refl h am_refl).mp neg) am_refl
  have rn := ad_axis w (sign_unit w neg)
  have two {r t : X} (hr : rc_count Q e o r) (rr : IntrinsicSum Q r r t) :
      rpow_at Q e o n t e := by
    obtain ⟨q,_,pow,_⟩ := rpow_total w rn hr
    exact rpow_add w pow pow rr ((rpow_product w (sign_unit w neg) pow pow).mp (rpow_unit w hr))
  have pos : (∃ r, rc_count Q e o r ∧ IntrinsicSum Q r r m) → rpow_at Q e o n m e := by
    rintro ⟨_,hr,rr⟩
    exact two hr rr
  have minus : (∃ r t, rc_count Q e o r ∧ IntrinsicSum Q r r t ∧ IntrinsicSum Q t e m) → rpow_at Q e o n m n := by
    rintro ⟨_,_,hr,rr,step⟩
    exact rpow_succ (two hr rr) step (am_one_right w rn)
  refine ⟨ne,rpow_unit w hm,⟨?_,pos⟩,⟨?_,minus⟩⟩
  · intro yes
    exact (single_count w hm).resolve_right (fun h => ne (rpow_unique w (minus h) yes))
  intro yes
  exact (single_count w hm).resolve_left (fun h => ne (rpow_unique w yes (pos h)))

/-- Equal determinant rows of a form-preserving carrier and a
    frame give two unit phases. This does not require a second
    form-preservation assumption on the frame. -/
theorem single_lock (w : rw_marked Q e o f M D P)
    {F G H : X × X × X} (det : hp_det Q e o F G H z)
    (law : hs_preserves Q e o sign (hp_action Q e o f F G H))
    (minor : hp_minor Q e o p q r s y) (lock : SameRow Q z y) :
    NormAt Q e o z e ∧ NormAt Q e o y e ∧
    ∀ b, hp_minor Q e o p q r s b → NormAt Q e o b e := by
  obtain ⟨j,_,zj,_⟩ := am_star_total w (hp_det_axis w det)
  have zj' := hp_unitary_det w det law zj
  have lift {x : X} (zx : SameRow Q z x) : NormAt Q e o x e :=
    ⟨j,am_star_move w zj zx am_refl,am_move w zj' zx am_refl am_refl⟩
  exact ⟨lift am_refl,lift lock,fun _ m => lift (am_trans lock (hp_minor_unique w minor m))⟩

#print axioms single_count
#print axioms single_parity
#print axioms single_lock
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
