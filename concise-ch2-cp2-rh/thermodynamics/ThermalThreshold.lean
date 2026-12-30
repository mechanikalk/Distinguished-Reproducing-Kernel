import ThermalAmplitude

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

variable {B U V : X}

theorem thermal_live (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kd : K x x d) (curve : ResponseShell Q e o L d j)
    (pn : ro_positive Q e o n) (ne : IntrinsicSum Q n e h)
    (hd : ro_less Q e o h d) : ro_less Q e o n d ∧ ro_positive Q e o j := by
  obtain ⟨_,_,J,_,_,unique,pos,_⟩ := thermal_bounds w k' l' kd
  have ed := ro_trans w (show ro_less Q e o e h from ⟨n,pn,an_swap w ne⟩) hd
  exact ⟨ro_trans w (roc_next w ne) hd,ro_pos_transfer w (pos ed) (am_rev ((unique j).mp curve))⟩

/-- The two tail tests quantify over all gains and all sufficiently
    large readings. Each direction constructs the missing powers. -/
theorem thermal_double (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (bb : IntrinsicSum Q b b B) :
    AmplitudeDecay Q e o K L a b ↔ ShellDecay Q e o K L a B := by
  constructor
  · intro decay m pm
    obtain ⟨n,pn,test⟩ := decay m pm
    obtain ⟨h,ne⟩ := (an_group w).reversible.toProbeSum.total n e
    refine ⟨h,ro_rise w pn.1 (ro_unit w) ne,?_⟩
    intro x d j z V U kd curve hd mj zB da
    obtain ⟨nd,pj⟩ := thermal_live w k' l' kd curve pn ne hd
    obtain ⟨⟨p,amp⟩,all⟩ := thermal_amplitude w k' kd
    obtain ⟨pp,_,pg,gd⟩ := all p amp
    have pz := ro_times w pm pj mj
    obtain ⟨v,rv,zb,_⟩ := rpow_total w (am_star_axis w (ro_self w pz.1)) cb
    obtain ⟨u,_,pa,_⟩ := rpow_total w (ad_axis w pg) ca
    obtain ⟨s,vu,_⟩ := am_total w rv u
    exact (thermal_square_test w pz pp pg gd bb zb pa vu zB da).mp
      (test x d j p z v u s kd curve amp nd mj zb pa vu)
  intro decay m pm
  obtain ⟨n,pn,test⟩ := decay m pm
  obtain ⟨h,ne⟩ := (an_group w).reversible.toProbeSum.total n e
  refine ⟨h,ro_rise w pn.1 (ro_unit w) ne,?_⟩
  intro x d j p z v u s kd curve amp hd mj zb pa vu
  obtain ⟨nd,pj⟩ := thermal_live w k' l' kd curve pn ne hd
  obtain ⟨pp,_,pg,gd⟩ := (thermal_amplitude w k' kd).2 p amp
  have pz := ro_times w pm pj mj
  obtain ⟨V,_,zB,_⟩ := rpow_total w (am_star_axis w (ro_self w pz.1)) (count_add w cb cb bb)
  obtain ⟨U,_,da,_⟩ := rpow_total w (ad_axis w (am_reverse w gd)) ca
  exact (thermal_square_test w pz pp pg gd bb zb pa vu zB da).mpr
    (test x d j z V U kd curve nd mj zB da)

/-- The response is defined above every cutoff on actual diagonal
    outputs, with no premise that every state has a predecessor. -/
theorem thermal_samples (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (pm : ro_positive Q e o m) (pn : ro_positive Q e o n) :
    ∃ y x d j p z v u s, K y y x ∧ K x x d ∧ ResponseShell Q e o L d j ∧
      Amplitude Q e o K x o p ∧ ro_less Q e o n d ∧ am_mul Q e o m j z ∧
      rpow_at Q e o z b v ∧ rpow_at Q e o p a u ∧ am_mul Q e o v u s ∧
      ro_positive Q e o s := by
  obtain ⟨y,x,d,j,z,v,_,_,_,ky,kd,curve,nd,_,pj,mj,zb,_⟩ := thermal_far w k' l' ca cb pm pn
  obtain ⟨⟨p,amp⟩,all⟩ := thermal_amplitude w k' kd
  obtain ⟨pp,_,pg,_⟩ := all p amp
  obtain ⟨u,_,pa,_⟩ := rpow_total w (ad_axis w pg) ca
  obtain ⟨s,vu,_⟩ := am_total w (rpow_axis w zb) u
  exact ⟨y,x,d,j,p,z,v,u,s,ky,kd,curve,amp,nd,mj,zb,pa,vu,
    ro_times w (rpow_positive w (ro_times w pm pj mj) zb) (rpow_positive w pp pa) vu⟩

/-- For positive recovered counts a and b the unique ratio T=b/a
    passes the amplitude decay test exactly when T+T is below the unit. -/
theorem thermal_temperature (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) :
    ∃ t h B, ro_positive Q e o t ∧ am_mul Q e o a t b ∧
      (∀ y, am_mul Q e o a y b ↔ SameRow Q y t) ∧
      IntrinsicSum Q t t h ∧ IntrinsicSum Q b b B ∧
      (AmplitudeDecay Q e o K L a b ↔ ro_less Q e o B a) ∧
      (AmplitudeDecay Q e o K L a b ↔ ro_less Q e o h e) := by
  have ra := am_star_axis w (rc_self w ca)
  have pa : ro_positive Q e o a := ⟨roc_nonnegative w ca,na⟩
  have pb : ro_positive Q e o b := ⟨roc_nonnegative w cb,nb⟩
  obtain ⟨i,ri,_,_,ai,_⟩ := am_inverse w ra na
  obtain ⟨t,ib,_⟩ := am_total w ri b
  obtain ⟨_,prod,_⟩ := am_total w ra t
  have ab := am_move w prod am_refl am_refl (am_rev (am_assoc w ai ib am_one_left prod))
  obtain ⟨h,tt⟩ := (an_group w).reversible.toProbeSum.total t t
  obtain ⟨B,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  obtain ⟨v,av,_⟩ := am_total w ra h
  have aB := am_move w av am_refl am_refl ((an_group w).single (ag_distrib w tt ab ab av) bb)
  have cut := (thermal_double w k' l' ca cb bb).trans
    (thermal_sharp w k' l' ca (count_add w cb cb bb) (ro_rise w pb.1 pb bb).2)
  refine ⟨t,h,B,ro_times w (inverse_positive w pa ai) pb ib,ab,?_,tt,bb,cut,
    cut.trans (ro_dilate w pa aB (am_one_right w ra)).symm⟩
  intro y
  exact ⟨fun ay => (am_cancel w na ay ab).mpr am_refl,
    fun yt => am_move w ab am_refl (am_rev yt) am_refl⟩

#print axioms thermal_live
#print axioms thermal_double
#print axioms thermal_samples
#print axioms thermal_temperature
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
