import BPgReturn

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

/-- The comparison at d absorbs a possible extra copy at the endpoint.
    After replacing r by m + 1, the extra dp together with p costs sp,
    which is at most pm. Positivity of p is not needed for this bound. -/
theorem bmv_cost (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (_np : ¬ SameRow Q p o)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e s)
    (ha : rc_count Q e o a) (ae : IntrinsicSum Q a e v)
    (sv : am_mul Q e o s v x) (dp : am_mul Q e o d p y) (save : Within Q e o x y)
    (hr : rc_count Q e o r) (hm : rc_count Q e o m) (sm : Within Q e o s m)
    (step : SameRow Q r m ∨ IntrinsicSum Q m e r)
    (ar : am_mul Q e o a r u) (ur : IntrinsicSum Q u r l)
    (sl : am_mul Q e o s l g) (pg : IntrinsicSum Q p g h)
    (pm : am_mul Q e o p m t) (st : am_mul Q e o s t k) : Within Q e o h k := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hs := rc_succ hd de
  have hy := count_mul w hd hp dp
  obtain ⟨z,_,vr⟩ := cd_mul w (rc_succ ha ae) hr
  have zl := grp.single (ad_right w grp ae ar am_one_left vr) ur
  have xr := am_compose w sv (am_move w vr am_refl am_refl zl) sl
  obtain ⟨b,me⟩ := plus m e
  have rb : Within Q e o r b := by
    rcases step with rm|mr
    · exact ⟨e,count_one w,(ag_rows w rm am_refl am_refl).mpr me⟩
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (grp.single mr me)⟩
  obtain ⟨i,_,yr⟩ := cd_mul w hy hr
  obtain ⟨c,_,yb⟩ := cd_mul w hy (rc_succ hm me)
  have gi := be_mono w hr save (aq_comm w xr (cd_axis w hr)) (aq_comm w yr (cd_axis w hr))
  have gc := within_trans w gi (be_mono w hy rb yr yb)
  obtain ⟨j,_,ym⟩ := cd_mul w hy hm
  obtain ⟨q,_,ps⟩ := cd_mul w hp hs
  have jy := ag_distrib w me ym (am_one_right w (cd_axis w hy)) yb
  have yp := ag_distrib w de (aq_comm w dp (cd_axis w hp)) (am_one_right w (cd_axis w hp)) ps
  have jt := ad_right w grp de (bhc_assoc w dp pm ym) am_one_left st
  obtain ⟨f₁,cp⟩ := plus c p
  exact within_trans w (bds_harmonic_add w gc (bo_inside w) (an_swap w pg) cp)
    (bds_harmonic_add w (bo_inside w) (be_mono w hp sm ps pm) (az_rotate w jy yp cp) jt)

#print axioms bmv_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
