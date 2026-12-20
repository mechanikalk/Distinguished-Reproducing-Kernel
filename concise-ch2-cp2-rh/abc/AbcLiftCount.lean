import AbcLiftOnce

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

/-- Compare the factorizations after each prime step of the degree.
    The intermediate sum contains c, so the same p remains available.
    The two factors of the composed quotient add the very same tallies. -/
theorem abc_lift_count (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e l)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (odd : ¬ CountDvd Q e o l d)
    (ad : rpow_at Q e o a d x) (bd : rpow_at Q e o b d y) (xy : IntrinsicSum Q x y z)
    (cq : am_mul Q e o c q z) (hp : CountPrime Q e o p) (pc : CountDvd Q e o p c) :
    ∃ j, CountMultiplicity Q e o p d j ∧ CountMultiplicity Q e o p q j := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  refine count_prime_induction w hd nd (fun k => ¬ CountDvd Q e o l k →
    ∀ X' Y Z Q', rpow_at Q e o a k X' → rpow_at Q e o b k Y →
      IntrinsicSum Q X' Y Z → am_mul Q e o c Q' Z →
      ∃ j, CountMultiplicity Q e o p k j ∧ CountMultiplicity Q e o p Q' j)
    ?_ ?_ odd x y z q ad bd xy cq
  · intro k ke _ X' Y Z Q' ax by' sum cQ
    have xa := rpow_congr w ax (rpow_one w (cd_axis w point.1)) am_refl ke
    have yb := rpow_congr w by' (rpow_one w (cd_axis w point.2.1)) am_refl ke
    have zc := (an_group w).single ((ag_rows w xa yb am_refl).mp sum) point.2.2.2.2.2.1
    have qe := (am_cancel w nc cQ (am_one_right w (cd_axis w hc))).mpr zc
    exact ⟨o,tally_start ke am_refl,tally_start qe am_refl⟩
  intro D' k K prime hk _ ih Dk avoid X' Y Z Q' ax by' sum cQ
  have kD := aq_comm w Dk (cd_axis w hk)
  have ok : ¬ CountDvd Q e o l k := fun lk => avoid (cd_trans w lk ⟨D',prime.1,kD⟩)
  have oD : ¬ CountDvd Q e o l D' := fun lD => avoid (cd_trans w lD ⟨k,hk,Dk⟩)
  obtain ⟨i,t,hi,ii,tk⟩ := (abc_lift_parity w two hk).mp ok
  obtain ⟨A,B,C,_,_,U,_,_,_,_,_,_,_,ak,bk,out,hU,_,cU,_⟩ := abc_raised_data w point hi ii tk
  obtain ⟨u,ku,Uu⟩ := ih ok A B C U ak bk out.2.2.2.2.2.1 cU
  obtain ⟨j,g,hj,jj,gD⟩ := (abc_lift_parity w two prime.1).mp oD
  obtain ⟨I,ai,_⟩ := abc_power w out.1 out.2.2.1 prime.1
  obtain ⟨J,bj,_⟩ := abc_power w out.2.1 out.2.2.2.1 prime.1
  have aX := rpow_move w ai am_refl am_refl (rpow_unique w (abc_power_iterate w ak ai kD) ax)
  have bY := rpow_move w bj am_refl am_refl (rpow_unique w (abc_power_iterate w bk bj kD) by')
  obtain ⟨V,hV,CV⟩ := abc_odd_power_divides w out.1 out.2.1 out.2.2.2.2.2.1 hj jj gD aX bY sum
  have nz := abc_add_live w (abc_power_count w out.1 aX) (abc_power_count w out.2.1 bY)
    (abc_power_live w out.1 out.2.2.1 aX) sum
  have nV := fun vo => nz ((am_zero w CV).mpr (.inr vo))
  obtain ⟨v,Dv,Vv⟩ := abc_lift_addend w out two prime oD aX bY sum hV nV CV hp
    (cd_trans w pc ⟨U,hU,cU⟩)
  obtain ⟨R,hR,UV⟩ := cd_mul w hU hV
  obtain ⟨S,_,cR⟩ := cd_mul w hc hR
  have RQ := (am_cancel w nc cR cQ).mpr (am_congr w (am_compose w cU UV cR) CV am_refl am_refl)
  obtain ⟨L,uv⟩ := plus u v
  exact ⟨L,tally_product w ku Dv kD uv,tally_product w Uu Vv (am_move w UV am_refl am_refl RQ) uv⟩

#print axioms abc_lift_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
