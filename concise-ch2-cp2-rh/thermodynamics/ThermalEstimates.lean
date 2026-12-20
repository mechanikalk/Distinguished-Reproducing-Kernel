import ThermalAccuracy

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Any attained relative tolerance forces a power of F above the
    gain. Test an even index beyond the cutoff and use H(2k) ≥ R^(2k) Z. -/
theorem thermal_accuracy_requires (w : rw_marked Q e o f M D P)
    (pq : ro_positive Q e o q) (ps : ro_positive Q e o S) (pv : ro_positive Q e o V)
    (sv : IntrinsicSum Q S V R) (pb : ro_positive Q e o B) (pz : ro_positive Q e o Z)
    (bal : StepBalance Q e o q R S V B Z) (rr : am_mul Q e o R R c)
    (cf : am_mul Q e o c F e) (pm : ro_positive Q e o m)
    (accuracy : ShellAccuracy Q e o q R S Z m) :
    ∃ k h, rpow_at Q e o F k h ∧ ro_less Q e o m h := by
  obtain ⟨N,cn,test⟩ := accuracy
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,ne⟩ := total N e
  obtain ⟨n,kk⟩ := total k k
  have ck := rc_succ cn ne
  have nk := roc_next w ne
  have kn : ro_less Q e o k n := ⟨k,⟨roc_nonnegative w ck,roc_live w cn ne⟩,kk⟩
  have pr := ro_rise w ps.1 pv sv
  have cc := count_add w ck ck kk
  obtain ⟨A,sum⟩ := thermal_sum_exists w (am_star_axis w (ro_self w pq.1))
    (ad_axis w rr) (am_star_axis w (ro_self w ps.1)) cc
  obtain ⟨H,⟨r,s,W,z,u,rn,sn,sw,rz,wb,zu⟩,ah⟩ := thermal_telescopes w (ad_axis w rr)
    (am_star_axis w (ro_self w ps.1)) sv bal sum
  have rm := am_star_axis w (ro_self w pm.1)
  obtain ⟨t,mh,_⟩ := am_total w rm H
  obtain ⟨v,mz,_⟩ := am_total w rm z
  obtain ⟨p,mu,_⟩ := am_total w rm u
  have tz := test n cc (ro_trans w nk kn) A H t sum ah mh
  have nw := (thermal_term_sign w ps ⟨V,pv,sv⟩ rn sn sw).1
  have np := ro_product w pm.1 (ro_product w nw pb.1 wb) mu
  have vz := shell_below w (ag_distrib w zu mz mu mh) np tz
  obtain ⟨h,_,fk,_⟩ := rpow_total w (ad_axis w (am_reverse w cf)) ck
  have zh := thermal_restore w rr cf kk rn fk rz (am_star_axis w (ro_self w pz.1))
  exact ⟨k,h,fk,(ro_dilate w (ro_times w (rpow_positive w pr rn) pz rz)
    (aq_comm w mz (ad_axis w zh)) zh).mpr vz⟩

/-- Conversely, a power F^k above twice the gain suffices. The
    index 4k comes from squaring the amplitude and doubling the tail. -/
theorem thermal_accuracy_suffices (w : rw_marked Q e o f M D P)
    (pq : ro_positive Q e o q) (ps : ro_positive Q e o S) (pv : ro_positive Q e o V)
    (sv : IntrinsicSum Q S V R) (pb : ro_positive Q e o B) (pz : ro_positive Q e o Z)
    (bal : StepBalance Q e o q R S V B Z) (rr : am_mul Q e o R R c)
    (cf : am_mul Q e o c F e) (pm : ro_positive Q e o m)
    (mm : IntrinsicSum Q m m l) (fk : rpow_at Q e o F k h) (lh : ro_less Q e o l h) :
    ShellAccuracy Q e o q R S Z m := by
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨n,kk⟩ := total k k
  obtain ⟨i,nn⟩ := total n n
  have cn := count_add w (rpow_count fk) (rpow_count fk) kk
  have pr := ro_rise w ps.1 pv sv
  have sr : ro_less Q e o S R := ⟨V,pv,sv⟩
  have rs := am_star_axis w (ro_self w ps.1)
  obtain ⟨A,sum⟩ := thermal_sum_exists w (am_star_axis w (ro_self w pq.1)) (ad_axis w rr) rs cn
  have na := thermal_sum_sign w pq ps sr sum
  obtain ⟨H,gap,ah⟩ := thermal_telescopes w (ad_axis w rr) rs sv bal sum
  obtain ⟨r,z,G,p,t,rn,rz,next,zz,gp,pp⟩ := thermal_gap_bound w pr ps sr pb pz na ah gap nn
  have zh := thermal_restore w rr cf kk rn fk rz (am_star_axis w (ro_self w pz.1))
  have rm := am_star_axis w (ro_self w pm.1)
  obtain ⟨v,mz,_⟩ := am_total w rm z
  obtain ⟨u,mt,_⟩ := am_total w rm t
  obtain ⟨a,zl,_⟩ := am_total w (ad_axis w zh) l
  have zm := aq_comm w mz (ad_axis w zh)
  have au := (an_group w).single (ag_distrib w mm zm zm zl) (ag_distrib w zz mz mz mt)
  have uz := (ro_dilate w (ro_times w (rpow_positive w pr rn) pz rz)
    (am_move w zl am_refl am_refl au) zh).mp lh
  obtain ⟨b,mg,_⟩ := am_total w rm G
  exact thermal_accuracy_after w pq ps pv sv bal pm next mg
    (ro_trans w ((ro_dilate w pm mg mt).mp ⟨p,pp,gp⟩) uz)

#print axioms thermal_accuracy_requires
#print axioms thermal_accuracy_suffices
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
