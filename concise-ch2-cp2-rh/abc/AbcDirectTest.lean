import AbcDirectCommon
import AbcDirectThreshold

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

variable {H N T U V B F : X}

/-- For fixed H and k, can one discard a fixed multiple of the
    radical and control the remaining cases by the two residue tests?
    Neither the powered sum nor its radical enters the question. -/
def AbcDirectTest (Q : X → X → Prop) (e o H : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ N, rc_count Q e o N ∧ (¬ SameRow Q N o) ∧
      ∀ a b c n r T V B l, AbcPoint Q e o a b c n r →
        AbcDirectProbe Q e o a b c n H T → am_mul Q e o c T V →
        am_mul Q e o N r B → Smaller Q e o B V → IntrinsicSum Q k e l →
        AbcDirectCheck Q e o c r l T

/-- At heights c ≤ F the simultaneous reading satisfies cT ≤ F·F^d
    for any positive degree d covering the tested degrees. -/
theorem abc_direct_small (w : rw_marked Q e o f M D P) {G : X}
    (base : AbcPoint Q e o a b c n r)
    (nd : ¬ SameRow Q d o) (data : AbcDirectData Q e o a b c d x y z m s q U)
    (hT : rc_count Q e o T) (TU : CountDvd Q e o T U) (cT : am_mul Q e o c T V)
    (hF : rc_count Q e o F) (Fd : rpow_at Q e o F d G) (FG : am_mul Q e o F G N)
    (Nr : am_mul Q e o N r B) (nN : ¬ SameRow Q N o) (cF : Within Q e o c F) :
    Within Q e o V B := by
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w base
  have qy : CountDvd Q e o q y :=
    ⟨b,base.2.1,aq_comm w data.2.2.2 (cd_axis w data.2.2.1)⟩
  have Ty := cd_trans w TU (cd_trans w (abc_direct_dvd w base nd data) qy)
  have Tz := within_trans w (divisor_within w hT data.2.1.2.2.2.1 Ty)
    (show Within Q e o y z from ⟨x,data.2.1.1,an_swap w data.1.2.2.1⟩)
  have TG := within_trans w Tz (abc_power_mono w hc hF cF data.1.2.1 Fd)
  have VN := abc_mul_mono w hc (abc_power_count w hF Fd) cF TG cT FG
  exact within_trans w VN (divisor_within w (count_mul w hF (abc_power_count w hF Fd) FG)
    (aq_live w Nr nN nr) ⟨r,hr,Nr⟩)

theorem abc_direct_forward (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (all : AbcUniform Q e o) : AbcDirectTest Q e o H := by
  intro k hk _
  obtain ⟨d,hd,nd,cover⟩ := count_common_multiple w hH
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨F,hF,nF,bound⟩ := abc_direct_threshold w all (rc_succ hk kj) (roc_live w hk kj) hd nd
  obtain ⟨G,Fd,hG,nG,_⟩ := abc_power w hF nF hd
  obtain ⟨N,hN,FG⟩ := cd_mul w hF hG
  have nN := aq_live w FG nF nG
  refine ⟨N,hN,nN,?_⟩
  intro a b c n r T V B l base probe cT Nr big kl
  have hc := (abc_positive w base).1
  obtain ⟨x,y,z,m,s,q,U,data⟩ := abc_direct_data w base hd nd
  obtain ⟨S,_,_,unique,_,_,common⟩ := abc_direct_identify w base hH
  have SU := common d x y z m s q U nd data (fun i hi _ => cover i hi.1 hi.2.1)
  have TU := cd_move w SU (unique T probe) am_refl
  have high := (abc_order w hc hF).resolve_left fun cF =>
    read_no_back w big (abc_direct_small w base nd data probe.1 TU cT hF Fd FG Nr nN cF)
  have check := abc_direct_lower w hc probe.1 data.1.2.2.2.1 (abc_direct_equal w base nd data).1 TU
    (bound a b c n r x y z m s q U base data high)
  have lj := (an_group w).single kl kj
  intro v A R Y cv vl rl Rc
  exact check v A R Y cv (rpow_move w vl am_refl lj am_refl)
    (rpow_move w rl am_refl lj am_refl) Rc

#print axioms AbcDirectTest
#print axioms abc_direct_small
#print axioms abc_direct_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
