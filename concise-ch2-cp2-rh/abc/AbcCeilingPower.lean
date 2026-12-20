import AbcPatternLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k h F X' B W U L M' T : X}

/-- The selected base B is at most twice its predecessor b. When
    L 2^k < B, the next power of b absorbs both L and the doubling
    at each step, giving L B^k ≤ b^(k+1) ≤ b^h < X'. -/
theorem abc_ceiling_power (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e F) (hk : rc_count Q e o k) (kh : Smaller Q e o k h)
    (bnd : AbcRadix Q e o h X' B) (bk : rpow_at Q e o B k W)
    (fk : rpow_at Q e o F k U) (hL : rc_count Q e o L)
    (lu : am_mul Q e o L U M') (mb : Smaller Q e o M' B) (lw : am_mul Q e o L W T) :
    Smaller Q e o T X' := by
  obtain ⟨hB,eB,b,x,_,hb,bB,bx,_,xX,_⟩ := bnd
  have Mb := abc_radix_previous w bB mb
  obtain ⟨a,ha,ea⟩ := abc_radix_previous w bB eB
  have nb : ¬ SameRow Q b o := fun bo => am_one_live w
    (ro_proper w (roc_nonnegative w (count_one w)) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl bo).mp ea)).1
  have hF := rc_succ (count_one w) two
  obtain ⟨r,hr,Fb⟩ := cd_mul w hF hb
  have bb := (ri_double w two).mp Fb
  have Br : Within Q e o B r :=
    ⟨a,ha,an_swap w (az_rotate w (an_swap w ea) (an_swap w bB) bb)⟩
  obtain ⟨p,bp,hp,_⟩ := abc_power w hb nb hk
  have hU := abc_power_count w hF fk
  obtain ⟨q,hq,Up⟩ := cd_mul w hU hp
  have Wq := abc_power_mono w hB hr Br bk ((rpow_product w Fb fk bp).mpr Up)
  obtain ⟨s,_,Lq⟩ := cd_mul w hL hq
  obtain ⟨v,hv,bv⟩ := cd_mul w hb hp
  have Ts := abc_mul_mono w hL hq (abc_within_self w L) Wq lw Lq
  have sv := abc_mul_mono w (count_mul w hL hU lu) hp Mb (abc_within_self w p)
    (am_compose w lu Up Lq) bv
  obtain ⟨g,hg,ng,kg⟩ := kh
  obtain ⟨d,hd,dg⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨i,ki⟩ := (an_group w).reversible.toProbeSum.total k e
  have id' := an_swap w (az_rotate w dg (an_swap w ki) (an_swap w kg))
  obtain ⟨u,bu,hu,_⟩ := abc_power w hb nb hd
  have vx := divisor_within w hv (abc_power_live w hb nb bx)
    ⟨u,hu,(rpow_add_iff w (rpow_succ bp ki bv) bu id').mp bx⟩
  have Tx := within_trans w Ts (within_trans w sv vx)
  obtain ⟨j,hj,nj,xj⟩ := xX
  have hX := count_add w (abc_power_count w hb bx) hj xj
  have hT := count_mul w hL (abc_power_count w hB bk) lw
  exact (abc_order w hX hT).resolve_left fun XT =>
    read_no_back w ⟨j,hj,nj,xj⟩ (within_trans w XT Tx)

#print axioms abc_ceiling_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
