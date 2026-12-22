import OPShiftGap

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


/-- The two selected centers suffice for all readings, including
    the case in which the two maxima occur at the same index. -/
theorem op_shift_charge {F Y B V : X} (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hp : CountPrime Q e o p) (miss : ¬ CountDvd Q e o p F)
    (hY : rc_count Q e o Y) (yy : am_mul Q e o Y Y V)
    (prod : OPBatch Q e o F a m u) (mm : IntrinsicSum Q m m v)
    (full : OPFact Q e o v B) (bv : am_mul Q e o B V y)
    (cover : ∀ j d z g n, rc_count Q e o j → Within Q e o j m → am_mul Q e o F j d →
      IntrinsicSum Q a d z → am_mul Q e o z z g → IntrinsicSum Q g e n →
      OPPrimePart Q e o p n Y) : OPPrimePart Q e o p u y := by
  have hm := (op_batch_live w hF ha prod).1
  obtain ⟨k,i,x,b,c,hk,km,fk,ai,xx,be,best⟩ := op_shift_peak w hF ha hm hp
  have hi := count_mul w hF hk fk
  have hx := count_add w ha hi ai
  have nx : ¬ SameRow Q x o := fun xo => na (ro_proper w (roc_nonnegative w ha)
    (roc_nonnegative w hi) ((ag_rows w am_refl am_refl xo).mp ai)).1
  obtain ⟨h,l,z,t,hh,hm',fh,al,xz,top⟩ := op_shift_sum w hF ha hm hp hx nx
  refine op_shift_total w hF ha hp hk km hh hm' hY yy ?_ prod mm full bv
  intro j d a' g n r s q hj jm fj ad sq ge hr wr hs ws rs
  have charge := cover j d a' g n hj jm fj ad sq ge
  rcases wr with ⟨_,ry⟩|⟨nr,gap⟩
  · exact op_part_trans charge (op_part_dvd w ⟨s,hs,am_move w rs ry am_refl am_refl⟩)
  rcases ws with ⟨_,sy⟩|⟨_,dist⟩
  · exact op_part_trans charge (op_part_dvd w
      ⟨r,hr,am_move w (aq_comm w rs (cd_axis w hs)) sy am_refl am_refl⟩)
  obtain ⟨U,xa⟩ := (an_group w).reversible.toProbeSum.total x a'
  have ha' := count_add w ha (count_mul w hF hj fj) ad
  have hU := count_add w hx ha' xa
  have nU : ¬ SameRow Q U o := fun uo => nx (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w ha') ((ag_rows w am_refl am_refl uo).mp xa)).1
  obtain ⟨T,_,ru⟩ := cd_mul w hr hU
  have left := op_shift_gap w hF ha hp miss hk hj fk ai fj ad xx be sq ge
    (best j d a' g n hj jm fj ad sq ge) hr gap xa ru
  have right := op_shift_linear w hF hp miss fh al fj ad xz xa (top j d a' U hj jm fj ad xa) hs dist
  exact op_part_trans left (op_part_mul w hp hr nr hU nU hs
    (op_part_dvd w (cd_self w hr)) right ru rs)

#print axioms op_shift_charge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
