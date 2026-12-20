import ThermalDouble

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

/-- Relative error below 1/m from some count onward. This test only
    uses the finite sums. It mentions neither a stationary pair nor
    the powers which will control the error. -/
def ShellAccuracy (Q : X → X → Prop) (e o q R S Z m : X) : Prop :=
  ∃ N, rc_count Q e o N ∧ ∀ n, rc_count Q e o n → ro_less Q e o N n →
    ∀ A H u, ShellSum Q e o q R S n A → IntrinsicSum Q A H Z →
      am_mul Q e o m H u → ro_less Q e o u Z

/-- Once an error test passes it continues to pass. Each additional
    count removes a nonnegative measured term from the remainder. -/
theorem thermal_accuracy_after (w : rw_marked Q e o f M D P)
    (pq : ro_positive Q e o q) (ps : ro_positive Q e o S) (pv : ro_positive Q e o V)
    (sv : IntrinsicSum Q S V R) (bal : StepBalance Q e o q R S V B Z)
    (pm : ro_positive Q e o m) (gap : ShellGap Q e o R S B Z k G)
    (mg : am_mul Q e o m G v) (vz : ro_less Q e o v Z) :
    ShellAccuracy Q e o q R S Z m := by
  have ck : rc_count Q e o k := by
    obtain ⟨_,_,_,_,_,rk,_⟩ := gap
    exact rpow_count rk
  refine ⟨k,ck,?_⟩
  intro n cn kn A H u sum ah mu
  have rr := am_star_axis w (ro_self w (ro_rise w ps.1 pv sv).1)
  have rs := am_star_axis w (ro_self w ps.1)
  obtain ⟨T,gt,at'⟩ := thermal_telescopes w rr rs sv bal sum
  have mt := am_move w mu am_refl ((an_group w).cancel ah at' am_refl) am_refl
  obtain ⟨l,cl,_,kl⟩ := (roc_gap w ck cn).mp kn
  have tail : ∀ i, IntrinsicSum Q k l i →
      ∃ h t, ShellGap Q e o R S B Z i h ∧ am_mul Q e o m h t ∧ ro_less Q e o t Z := by
    refine rc_induct cl (fun j => ∀ i, IntrinsicSum Q k j i →
      ∃ h t, ShellGap Q e o R S B Z i h ∧ am_mul Q e o m h t ∧ ro_less Q e o t Z) ?_ ?_
    · intro j jo i kj
      have ki := (rc_add_zero w jo).mp kj
      obtain ⟨r,s,W,z,b,rk,sk,rest⟩ := gap
      exact ⟨G,v,⟨r,s,W,z,b,rpow_move w rk am_refl ki am_refl,
        rpow_move w sk am_refl ki am_refl,rest⟩,mg,vz⟩
    intro j a _ ih ja i ka
    obtain ⟨b,kj⟩ := (an_group w).reversible.toProbeSum.total k j
    obtain ⟨h,t,gh,mh,tz⟩ := ih b kj
    obtain ⟨r,s,W,z,y,rn,sn,sw,rest⟩ := gh
    obtain ⟨p,qp,_⟩ := am_total w (am_star_axis w (ro_self w pq.1)) W
    obtain ⟨g,gg,pg⟩ := thermal_gap_step w sv bal ⟨r,s,W,z,y,rn,sn,sw,rest⟩
      ((rc_add_step w ja kj).mp ka) rn sn sw qp
    obtain ⟨d,md,_⟩ := am_total w (ad_axis w mh) p
    obtain ⟨c,mc,_⟩ := am_total w (ad_axis w mh) g
    have np := ro_product w pq.1 (thermal_term_sign w ps ⟨V,pv,sv⟩ rn sn sw).1 qp
    exact ⟨g,c,gg,mc,shell_below w (an_swap w (ag_distrib w pg md mc mh))
      (ro_product w pm.1 np md) tz⟩
  obtain ⟨h,t,gh,mh,tz⟩ := tail n kl
  exact ro_lt_rows w tz (am_congr w mh mt am_refl (thermal_gap_unique w gh gt)) am_refl

/-- If R² F = 1, multiplying R^(2k) Z by F^k restores Z. -/
theorem thermal_restore (w : rw_marked Q e o f M D P)
    (rr : am_mul Q e o R R c) (cf : am_mul Q e o c F e)
    (kk : IntrinsicSum Q k k n) (rn : rpow_at Q e o R n r)
    (fk : rpow_at Q e o F k h) (rz : am_mul Q e o r Z z) (az : Aligned Q e Z) :
    am_mul Q e o z h Z := by
  obtain ⟨u,_,rk,_⟩ := rpow_total w (ad_axis w rr) (rpow_count fk)
  have ck := (rpow_product w rr rk rk).mpr ((rpow_add_iff w rk rk kk).mp rn)
  have rh := (rpow_product w cf ck fk).mp (rpow_unit w (rpow_count fk))
  exact am_compose w (aq_comm w rz az) rh (am_one_right w az)

#print axioms ShellAccuracy
#print axioms thermal_accuracy_after
#print axioms thermal_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
