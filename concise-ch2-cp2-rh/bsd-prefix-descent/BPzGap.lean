import BSrReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- In the last half of the scan the drop is exactly the excess
    of twice the spacing over the endpoint. Earlier drops are counts. -/
theorem bpz_gap (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dn : Within Q e o d n) (gap : BSpGap Q e o n d r)
    (dd : IntrinsicSum Q d d a) (nr : IntrinsicSum Q n r b) :
    Within Q e o a b := by
  obtain ⟨j,hj,dj⟩ := dn
  obtain ⟨c,x,y,u,v,de,first,second,dx,cy,vr⟩ := gap
  have grp := an_group w
  rcases bsp_compare w hd (.inl hj) with le|lt
  · obtain ⟨g,hg,_,vg⟩ := bsp_slope w hd nd de hn first second dx cy
    have hr := count_move w hg (grp.cancel vg vr am_refl)
    exact within_trans w (bds_harmonic_add w (bo_inside w) le dd dj) ⟨r,hr,nr⟩
  have jx := bk_single w (ba_ones w) am_refl hd nd hj lt dj first
  have jy : SameRow Q j y := by
    rcases rc_cases hj with jo|⟨k,hk,kj⟩
    · have nl : Smaller Q e o n c := bl_before w
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ((rc_add_zero w jo).mp dj))⟩ de
      exact am_trans jo (am_rev (bsp_past w (rc_succ hd de) (roc_live w hd de) hn nl second))
    have kl := bh_then w ⟨e,count_one w,kj⟩ (bh_up w lt ⟨e,count_one w,de⟩)
    exact grp.single kj (bk_single w (ba_ones w) am_refl (rc_succ hd de)
      (roc_live w hd de) hk kl (defect_assoc w de (an_swap w kj) dj) second)
  obtain ⟨p,_,dp⟩ := cd_mul w hd hj
  have pj := ad_right w grp de dp am_one_left (am_move w cy am_refl (am_rev jy) am_refl)
  have pd := ag_distrib w jx dp (am_one_right w (cd_axis w hd)) dx
  obtain ⟨z,jr⟩ := grp.reversible.toProbeSum.total j r
  have zd := grp.cancel (az_rotate w pj jr vr) pd am_refl
  have ab := grp.single dd ((ag_rows w am_refl zd am_refl).mp (az_rotate w dj jr nr))
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ab⟩

#print axioms bpz_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
