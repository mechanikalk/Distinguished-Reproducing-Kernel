import BWReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n q d c u r A J F V B Z Y : X}

/-- If −V = g b² and J = g k, the other position is k times
    the reciprocal of b². The product excludes a zero denominator. -/
theorem bt_companion_swap (w : rw_marked Q e o f M D P)
    (nJ : ¬ SameRow Q J o) (jf : IntrinsicSum Q J F o)
    (law : BZLaw Q e o n q d c u A J) (left : BZDual Q e o A J V B)
    (vz : am_mul Q e o V Z F) (vr : IntrinsicSum Q V r o)
    (pos : ro_real_square Q e o r) :
    ∃ k, rc_count Q e o k ∧ CountDvd Q e o k J ∧ BFBy Q e o k Z := by
  have grp := an_group w
  obtain ⟨_,rm,_⟩ := am_total w (zr_axis w (zr_neg w left.1 vr)) Z
  have rz := am_move w rm am_refl am_refl
    (grp.cancel (ad_right w grp vr vz rm am_zero_left) (an_swap w jf) am_refl)
  have nr : ¬ SameRow Q r o := fun ro => nJ ((am_zero w rz).mpr (.inl ro))
  obtain ⟨g,hg,⟨k,hk,gk⟩,s,⟨b,hb,bb⟩,gs⟩ := (law.2.2.1 V B r left vr nr pos).1
  have ng : ¬ SameRow Q g o := fun go' => nJ ((am_zero w gk).mpr (.inl go'))
  have ns : ¬ SameRow Q s o := fun so => nr ((am_zero w gs).mpr (.inr so))
  have nb : ¬ SameRow Q b o := fun bo => ns ((am_zero w bb).mpr (.inl bo))
  have axis := am_closed w bb (ad_axis w bb)
  obtain ⟨_,sl,_⟩ := am_total w axis Z
  have lk := (am_cancel w ng (bhc_assoc w gs sl rz) gk).mpr am_refl
  have sz := am_move w sl am_refl am_refl lk
  obtain ⟨t,_,_,_,st,ts,_⟩ := am_inverse w axis ns
  have sq := bp_square_distance w hb (zr_whole w (.inl (count_one w))) nb bb st am_one_left
  exact ⟨k,hk,⟨g,hg,aq_comm w gk (cd_axis w hk)⟩,t,sq,
    aq_comm w (bhc_assoc w ts sz am_one_left) (cd_axis w hk)⟩

/-- A pair with product −J has a negative member. Its divisor
    determines a complementary divisor representing the positive one. -/
theorem bt_companion (w : rw_marked Q e o f M D P) (hJ : rc_count Q e o J)
    (nJ : ¬ SameRow Q J o) (jf : IntrinsicSum Q J F o)
    (law : BZLaw Q e o n q d c u A J) (left : BZDual Q e o A J V B)
    (right : BZDual Q e o A J Z Y) (vz : am_mul Q e o V Z F) :
    ∃ g, rc_count Q e o g ∧ CountDvd Q e o g J ∧
      (BFBy Q e o g V ∨ BFBy Q e o g Z) := by
  rcases rr_sign w (zr_real w left.1) with pv|⟨r,pr,vr⟩
  · rcases rr_sign w (zr_real w right.1) with pz|⟨r,pr,zr⟩
    · exact (nJ (ro_proper w (roc_nonnegative w hJ) (ro_product w pv pz vz) jf).1).elim
    obtain ⟨g,hg,gj,rep⟩ := bt_companion_swap w nJ jf law right
      (aq_comm w vz (zr_axis w right.1)) zr pr
    exact ⟨g,hg,gj,.inl rep⟩
  obtain ⟨g,hg,gj,rep⟩ := bt_companion_swap w nJ jf law left vz vr pr
  exact ⟨g,hg,gj,.inr rep⟩

#print axioms bt_companion_swap
#print axioms bt_companion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
