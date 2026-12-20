import AbcFoldPower
import AbcRaisedCompare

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

variable {H I J L R U V W : X}

/-- A comparison at one radical and coefficient gives the comparison
    at any larger radical and coefficient, for the same height. -/
theorem abc_fold_enlarge (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hs : rc_count Q e o s) (rs : Within Q e o r s)
    (hH : rc_count Q e o H) (HI : Within Q e o H I)
    (bound : AbcEstimate Q e o c r k H) : AbcEstimate Q e o c s k I := by
  rintro x y z ⟨ck,⟨l,kl,sl⟩,Iy⟩
  obtain ⟨u,_,rl,_⟩ := rpow_total w (cd_axis w hr) (rpow_count sl)
  obtain ⟨v,_,Hu⟩ := cd_mul w hH (abc_power_count w hr rl)
  exact within_trans w (bound x u v ⟨ck,⟨l,kl,rl⟩,Hu⟩)
    (abc_mul_mono w hH (abc_power_count w hs sl) HI (abc_power_mono w hr hs rs rl sl) Hu Iy)

/-- Index j+1 = (k+1)d. The cost of transferring a coefficient H at
    j to the original pair at k is exactly the chosen factor d^(k+1).
    This proof makes no claim of optimality for that factor. -/
theorem abc_fold_transfer (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (data : AbcFoldPower Q e o a b c n r d x y z m s)
    (ht : rc_count Q e o t) (td : IntrinsicSum Q t e d)
    (kl : IntrinsicSum Q k e l) (kd : am_mul Q e o k d u) (ut : IntrinsicSum Q u t j)
    (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o)
    (dl : rpow_at Q e o d l V) (HV : am_mul Q e o H V I)
    (bound : AbcEstimate Q e o z s j H) : AbcEstimate Q e o c r k I := by
  obtain ⟨hc,nc,_,_,hr,_⟩ := abc_positive w point
  obtain ⟨_,cz,out,_,_,size⟩ := data
  have hd := rc_succ ht td
  have nd := roc_live w ht td
  have hl := rpow_count dl
  have hV := abc_power_count w hd dl
  have hI := count_mul w hH hV HV
  have nI := aq_live w HV nH (abc_power_live w hd nd dl)
  obtain ⟨v,ct,hv,nv,_⟩ := abc_power w hc nc ht
  obtain ⟨R,hR,rv⟩ := cd_mul w hr hv
  obtain ⟨U,hU,dR⟩ := cd_mul w hd hR
  have enlarged := abc_fold_enlarge w (abc_positive w out).2.2.2.2.1 hU (size t v R U ht td ct rv dR)
    hH (abc_within_self w H) bound
  obtain ⟨L,jL⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨T,_,ld⟩ := cd_mul w hl hd
  have ud := (rc_add_step w td ut).mpr jL
  have lL := am_move w ld am_refl am_refl
    ((an_group w).single (ad_right w (an_group w) kl kd am_one_left ld) ud)
  obtain ⟨W,Vd,hW,_⟩ := abc_power w hV (abc_power_live w hd nd dl) hd
  obtain ⟨B,hB,HW⟩ := cd_mul w hH hW
  have scaled := abc_estimate_scale w hd hR hH jL dR (abc_power_iterate w dl Vd lL) HW enlarged
  obtain ⟨A,Hd,hA,_⟩ := abc_power w hH nH hd
  obtain ⟨J,_,AW⟩ := cd_mul w hA hW
  have IJ := (rpow_product w HV Hd Vd).mpr AW
  have target := abc_fold_enlarge w hR hR (abc_within_self w R) hB
    (abc_mul_mono w hH hW (abc_radix_bound w nd hH nH Hd) (abc_within_self w W) HW AW) scaled
  intro p q g read
  obtain ⟨ck,⟨i,ki,ri⟩,Iq⟩ := read
  refine (abc_order w (abc_power_count w hc ck) (count_mul w hI (abc_power_count w hr ri) Iq)).resolve_right ?_
  intro ex
  have hj := count_add w (count_mul w (rpow_count ck) hd kd) ht ut
  obtain ⟨C,_,zj,_⟩ := rpow_total w (cd_axis w (abc_positive w out).1) hj
  obtain ⟨G,_,RL,_⟩ := rpow_total w (cd_axis w hR) (rc_succ hj jL)
  obtain ⟨F,_,JG⟩ := cd_mul w (abc_power_count w hI IJ) (abc_power_count w hR RL)
  exact read_no_back w (abc_raised_compare w point ht td hv nv ((rpow_step w ct td).mp cz) rv ct
    (abc_within_self w v) hI nI IJ kd ut ⟨ck,⟨i,ki,ri⟩,Iq⟩ ex ⟨zj,⟨L,jL,RL⟩,JG⟩)
    (target C G F ⟨zj,⟨L,jL,RL⟩,JG⟩)

#print axioms abc_fold_enlarge
#print axioms abc_fold_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
