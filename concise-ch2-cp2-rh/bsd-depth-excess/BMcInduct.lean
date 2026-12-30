import BMcBase
import BMcFresh

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d i l t : X}
variable {G : X → X → Prop} {A B h J : X}

/-- Induct on the period while allowing the exclusions to vary.
    A repeated prime scales both weights. A fresh prime joins the
    exclusions in the shorter comparison and supplies its own column. -/
theorem bmc_induct (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ii : am_mul Q e o i i J) (jd : IntrinsicSum Q J e d) (dl : IntrinsicSum Q d d l)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∀ s m, rc_count Q e o s → ¬ SameRow Q s o → CountDvd Q e o h s →
      (∀ p, CountPrime Q e o p → Within Q e o p l → CountDvd Q e o p s) →
      BSpAvoid Q e o s t →
      (∀ p, CountPrime Q e o p → CountDvd Q e o p t → BMcColumn Q e o G p) →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m → BMcAt Q e o G s t m := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  refine count_prime_induction w ht nt (fun a =>
    ∀ s m, rc_count Q e o s → ¬ SameRow Q s o → CountDvd Q e o h s →
      (∀ p, CountPrime Q e o p → Within Q e o p l → CountDvd Q e o p s) →
      BSpAvoid Q e o s a →
      (∀ p, CountPrime Q e o p → CountDvd Q e o p a → BMcColumn Q e o G p) →
      BOScan Q e o (BSpRough Q e o a (BAOnes Q e)) o a m → BMcAt Q e o G s a m) ?_ ?_
  · intro a ae s m hs ns div cut _ _ scan
    have ha := count_move w (count_one w) (am_rev ae)
    have na := fun ao => am_one_live w (am_trans (am_rev ae) ao)
    exact bmc_base w hA hB mask path ii jd dl hs ns div cut ae (bge_scan_one w ha na scan ae)
  intro p a b hp ha na prev pa s n hs ns div cut avoid strong next
  obtain ⟨m,scan⟩ := bo_exists w (bsp_rough_data w (ba_ones w) ha na) (rc_null am_refl) ha
  have hm := (bge_scan w ha na scan).1
  have step := bop_density w hp ha na pa scan next
  have pb : CountDvd Q e o p b := ⟨a,ha,pa⟩
  have ab : CountDvd Q e o a b := ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩
  have miss := avoid p hp pb
  have old := (bsp_avoid_mul w hp ha pa miss).mp avoid
  have cols : ∀ q, CountPrime Q e o q → CountDvd Q e o q a → BMcColumn Q e o G q :=
    fun q hq qa => strong q hq (cd_trans w qa ab)
  rcases cd_decide w hp.1 ha with hit|fresh
  · exact bmc_repeat w data hs ns ha na hm hp pa (step.1 hit)
      (prev s m hs ns div cut old cols scan)
  obtain ⟨g,hg,ps⟩ := cd_mul w hp.1 hs
  have sg : CountDvd Q e o s g := ⟨p,hp.1,aq_comm w ps (cd_axis w hs)⟩
  have keep := (bsp_avoid_more w hp hs ps a).mpr ⟨old,fresh⟩
  obtain ⟨r,hr,rp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  exact bmc_fresh w data fac hs ns ha na hm hp miss ps pa hr rp (step.2 fresh r rp)
    (strong p hp pb) (prev g m hg (aq_live w ps hp.2.1 ns) (cd_trans w div sg)
      (fun q hq ql => cd_trans w (cut q hq ql) sg) keep cols scan)

#print axioms bmc_induct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
