import OPFocusDonor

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


/-- Every full power in the pure remainder has prime length
    dividing the predecessor of r. Oddness excludes length two. -/
theorem op_focus_length (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (odd : ¬ CountDvd Q e o d r) (pow : rpow_at Q e o r k a)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (full : rpow_at Q e o q j y) (power : DivisorRead Q e o y c b)
    (nj : ¬ SameRow Q j o) (ba : CountDvd Q e o b a)
    (je : IntrinsicSum Q j e h) (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r) :
    CountPrime Q e o h ∧ (¬ CountDvd Q e o d h) ∧ CountDvd Q e o h l := by
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  have diff : ¬ SameRow Q r d := fun eq => odd (cd_move w (cd_self w hd) am_refl (am_rev eq))
  have rd : ¬ CountDvd Q e o r d := by
    intro hit
    rcases hit with ⟨x,hx,rx⟩
    exact diff (am_congr w (am_one_right w (cd_axis w hr.1)) rx am_refl
      (am_rev ((pd.2.2.2 r x hr.1 hx rx).resolve_left hr.2.2.1)))
  obtain ⟨hh,⟨z,yh,ze⟩,free⟩ := op_pure_order w two hr rd pow hq full power nj ba je
  refine ⟨hh,?_,?_⟩
  · intro dh
    have mj := (multiplicity_power w hr pow d).2 diff
    have nb := fun db => (multiplicity_support w pd mj).mp (cd_trans w db ba) am_refl
    have dj := (cd_decide w hd (rpow_count full)).resolve_right
      (fun miss => nb ((op_power_parity w two hq oq full power).mpr miss))
    obtain ⟨x,hx,dx⟩ := cd_diff w hd (count_one w) dj dh je
    exact pd.2.2.1 (factor_one w hd hx dx).1
  have hy := (count_read_counts w power.2).1
  have ry : ¬ CountDvd Q e o r y := by
    intro ry
    obtain ⟨i,_,pj,_⟩ := rpow_total w (cd_axis w hy) (rpow_count full)
    have iz := (rpow_step w pj je).mp yh
    have rz := cd_trans w ry ⟨i,op_period_power_count w hy pj,iz⟩
    obtain ⟨x,hx,rx⟩ := residue_dvd_transport w hr.1 ze rz
    exact hr.2.2.1 (factor_one w hr.1 hx rx).1
  obtain ⟨i,_,yl,_⟩ := rpow_total w (cd_axis w hy) hl
  exact (cd_decide w hh.1 hl).resolve_right (fun miss =>
    free ⟨l,i,miss,yl,op_prime_return w hr le hy ry yl⟩)

#print axioms op_focus_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
