import ParticleTelescope

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- At the first interior report the observed response plus
    twice (b+c) is b. No division enters this identity. -/
theorem particle_first_inner (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (rb : am_mul Q e o r b B) (rc : am_mul Q e o r c R)
    (zero : IntrinsicSum Q A B o) (ri : IntrinsicSum Q R i b)
    (ai : IntrinsicSum Q A i Y) (bc : IntrinsicSum Q b c p)
    (rp : am_mul Q e o r p z) : IntrinsicSum Q Y z b := by
  have add := (an_group w).reversible.toProbeSum.total
  have bb := ad_right w (an_group w) two am_one_left am_one_left rb
  obtain ⟨s,ab⟩ := add A b
  obtain ⟨u,ub⟩ := add R b
  have yr := particle_regroup w ai (an_swap w ri) ab
  have sb := particle_regroup w ab bb zero
  have yu := az_rotate w yr ub sb
  have uz := particle_regroup w ub bb (ag_distrib w (an_swap w bc) rc rb rp)
  exact az_rotate w yu uz (((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1)

/-- At the second interior report only the change of increment
    y + d survives, with the multiplier of the last shell. -/
theorem particle_second_inner (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e)
    (rb : am_mul Q e o r b B) (rc : am_mul Q e o r c R) (td : am_mul Q e o t d S)
    (zero : IntrinsicSum Q A B o) (ri : IntrinsicSum Q R i b) (sj : IntrinsicSum Q S j R)
    (kj : am_mul Q e o k j F) (hf : am_mul Q e o h F H)
    (ri' : am_mul Q e o r i u) (au : IntrinsicSum Q A u g) (gh : IntrinsicSum Q g H Y)
    (ty : am_mul Q e o t y c) (yd : IntrinsicSum Q y d l) (kl : am_mul Q e o k l z) :
    IntrinsicSum Q Y z o := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  obtain ⟨_,rR,_⟩ := am_total w (ad_axis w rb) R
  have gz := particle_regroup w au (ag_distrib w (an_swap w ri) ri' rR rb) zero
  have kc' := am_compose w (show am_mul Q e o r r k from by
    obtain ⟨_,rr,_⟩ := am_total w (ad_axis w rb) r
    have sum := ad_right w group two am_one_left am_one_left rr
    exact am_move w rr am_refl am_refl (group.single sum (az_rotate w three two four))) rc rR
  obtain ⟨v,hj,_⟩ := am_total w (ad_axis w hf) j
  have kh := raq_cross w hj kj hf
  have tj := particle_reassociate w third hj am_one_left
  obtain ⟨m,cs⟩ := add c S
  obtain ⟨n,tc,_⟩ := am_total w (ad_axis w ty) c
  have tl := particle_merge w yd ty td cs
  have mn := particle_regroup w cs sj (an_swap w (ad_right w group three rc am_one_left tc))
  obtain ⟨_,lf⟩ := add l v
  have same := (am_cancel w (roc_live w (rc_succ (count_one w) two) three)
    (particle_merge w lf tl tj mn) tc).mpr am_refl
  have lhc := (ag_rows w am_refl am_refl same).mp lf
  exact particle_regroup w gh (ag_distrib w (an_swap w lhc) kh kl kc') gz

/-- At the last report all intermediate differences telescope.
    The result is the third count times the last increment. -/
theorem particle_last_report (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (five : IntrinsicSum Q k e l)
    (rb : am_mul Q e o r b B) (rc : am_mul Q e o r c R) (td : am_mul Q e o t d S)
    (zero : IntrinsicSum Q A B o) (ri : IntrinsicSum Q R i b) (sj : IntrinsicSum Q S j R)
    (ti : am_mul Q e o t i E) (kj : am_mul Q e o k j F) (ls : am_mul Q e o l S G)
    (ae : IntrinsicSum Q A E p) (pf : IntrinsicSum Q p F q) (qg : IntrinsicSum Q q G Y)
    (tu : am_mul Q e o t u m) (bc : IntrinsicSum Q b c m)
    (ty : am_mul Q e o t y c) (yd : IntrinsicSum Q y d n)
    (un : IntrinsicSum Q u n v) : am_mul Q e o t v Y := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  obtain ⟨_,tr,_⟩ := am_total w (ad_axis w ti) R
  obtain ⟨_,ks,_⟩ := am_total w (ad_axis w kj) S
  have pr := particle_telescope w three ri rb tr ti zero ae (group.reversible.toProbeSum.zero (ra_origin w) b).1
  obtain ⟨z,br⟩ := add b R
  have qs := particle_telescope w four sj tr ks kj pr pf br
  have zs := particle_regroup w qs (ad_right w group five ks am_one_left ls) qg
  have mc := particle_regroup w bc (ad_right w group two am_one_left am_one_left rc) br
  obtain ⟨_,cs⟩ := add c S
  exact particle_merge w un tu (particle_merge w yd ty td cs) (az_rotate w mc cs zs)

#print axioms particle_first_inner
#print axioms particle_second_inner
#print axioms particle_last_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
