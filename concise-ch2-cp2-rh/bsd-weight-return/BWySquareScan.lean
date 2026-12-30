import BWySquareTerm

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

/-- At an active index p, the new entry u consumes exactly the
    difference between the two consecutive remainders. -/
theorem bwy_square_step (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (ha : rc_count Q e o a) (ap : IntrinsicSum Q a e p)
    (early : Within Q e o a k → SameRow Q x o)
    (later : Smaller Q e o k a → ∃ z s, rc_count Q e o z ∧
      am_mul Q e o a z v ∧ IntrinsicSum Q x z s ∧ am_mul Q e o k s v)
    (kp : Smaller Q e o k p) (pn : Within Q e o p n)
    (hit : BWySquareTerm Q e o n k v p u) (xu : IntrinsicSum Q x u y) :
    ∃ z s, rc_count Q e o z ∧ am_mul Q e o p z v ∧
      IntrinsicSum Q y z s ∧ am_mul Q e o k s v := by
  have hp := rc_succ ha ap
  obtain ⟨ka,na⟩ := bwy_square_prev w hk nk kp ap
  obtain ⟨d,_,prod⟩ := cd_mul w ha hp
  have du := hit.2.2 kp pn a d ap prod
  obtain ⟨z,hz,au⟩ := cd_mul w ha hit.1
  obtain ⟨r,_,pu⟩ := cd_mul w hp hit.1
  have pz := bhc_assoc w (aq_comm w prod (cd_axis w hp)) au du
  have ar := bhc_assoc w prod pu du
  have uz := an_swap w (ad_right w (an_group w) ap au am_one_left pu)
  rcases bds_bound w (.inl ha) hk with lt|ak
  · obtain ⟨t,s,_,at',xt,ks⟩ := later lt
    have rt := (am_cancel w na ar at').mpr am_refl
    have xr := (ag_rows w am_refl rt am_refl).mpr xt
    exact ⟨z,s,hz,pz,defect_assoc w xu uz xr,ks⟩
  have xr : IntrinsicSum Q x r r := an_swap w ((rc_add_zero w (early ak)).mpr am_refl)
  exact ⟨z,r,hz,pz,defect_assoc w xu uz xr,
    am_move w ar (count_bound_antisymm w ak ka) am_refl am_refl⟩

/-- Every prefix through n either has blank sum, or the current
    sum plus its nonnegative remainder still costs exactly v at k. -/
theorem bwy_square_scan (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (scan : BOScan Q e o (BWySquareTerm Q e o n k v) o n x) :
    rc_count Q e o x ∧ (SameRow Q x o ∨
      ∃ z s, rc_count Q e o z ∧ am_mul Q e o n z v ∧
        IntrinsicSum Q x z s ∧ am_mul Q e o k s v) := by
  have step := scan (fun p y => Within Q e o p n →
    rc_count Q e o p ∧ rc_count Q e o y ∧
    (Within Q e o p k → SameRow Q y o) ∧
    (Smaller Q e o k p → ∃ z s, rc_count Q e o z ∧
      am_mul Q e o p z v ∧ IntrinsicSum Q y z s ∧ am_mul Q e o k s v))
    (fun p y po yo _ => ⟨rc_null po,rc_null yo,fun _ => yo,fun kp =>
      (read_no_back w kp ⟨k,hk,an_swap w ((rc_add_zero w po).mpr am_refl)⟩).elim⟩)
    (by
      intro a p t y ha prev ap next pn
      have hp := rc_succ ha ap
      obtain ⟨_,u,hit,tu⟩ := next.resolve_right (fun bad => bad.1 (cd_zero w hp am_refl))
      have small : Within Q e o a p := ⟨e,count_one w,ap⟩
      obtain ⟨_,ht,early,later⟩ := prev (within_trans w small pn)
      refine ⟨hp,count_add w ht hit.1 tu,?_,fun kp =>
        bwy_square_step w hk nk ha ap early later kp pn hit tu⟩
      intro pk
      exact am_trans (am_rev ((rc_add_zero w (hit.2.1 (.inl pk))).mp tu))
        (early (within_trans w small pk)))
    (bo_inside w)
  refine ⟨step.2.1,?_⟩
  rcases bds_bound w (.inl step.1) hk with lt|le
  · exact .inr (step.2.2.2 lt)
  exact .inl (step.2.2.1 le)

#print axioms bwy_square_step
#print axioms bwy_square_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
