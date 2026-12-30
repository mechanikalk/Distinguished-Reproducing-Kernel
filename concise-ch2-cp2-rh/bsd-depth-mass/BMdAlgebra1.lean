import BPyReturn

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
variable {U U' Y Y' V V' W : X}

/-- Clearing the loss on a single step. With q = p², c + h = p and
    d = h + 1, the two upper comparisons give qU ≤ qU' + cY' + dU. -/
theorem bmd_algebra_loss (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o h)
    (hd : IntrinsicSum Q h e d) (ch : IntrinsicSum Q c h p) (pp : am_mul Q e o p p q)
    (hU : rc_count Q e o U) (hY' : rc_count Q e o Y')
    (yu : Within Q e o Y U) (yy : Within Q e o Y' Y)
    (usd : ∃ r s, am_mul Q e o p U r ∧ am_mul Q e o p U' s ∧ IntrinsicSum Q s Y r)
    (ysd : ∃ r s t, am_mul Q e o p Y r ∧ am_mul Q e o p Y' s ∧
      IntrinsicSum Q s Y t ∧ Within Q e o r t)
    (qu : am_mul Q e o q U r) (qu' : am_mul Q e o q U' s)
    (cy' : am_mul Q e o c Y' t) (du : am_mul Q e o d U y)
    (st : IntrinsicSum Q s t x) (xy : IntrinsicSum Q x y z) :
    Within Q e o r z := by
  obtain ⟨i,j,pu,pu',ji⟩ := usd
  obtain ⟨m,n,k,py,py',nk,mk⟩ := ysd
  obtain ⟨a,_,ha⟩ := cd_mul w hH hY'
  obtain ⟨b,_,hb⟩ := cd_mul w hH hU
  have grp := an_group w
  have ta := ad_right w grp ch cy' ha py'
  have bu := ad_right w grp hd hb am_one_left du
  obtain ⟨v,av⟩ := grp.reversible.toProbeSum.total a Y
  obtain ⟨g,tg⟩ := grp.reversible.toProbeSum.total t y
  have vy := bds_harmonic_add w (be_mono w hH (within_trans w yy yu) ha hb) yu av bu
  have kg := bds_harmonic_add w (bo_inside w) vy (az_rotate w ta av nk) tg
  have sm := ag_distrib w ji (bhc_assoc w pp pu' qu') py (bhc_assoc w pp pu qu)
  exact bds_harmonic_add w (bo_inside w) (within_trans w mk kg) sm (az_rotate w st tg xy)

#print axioms bmd_algebra_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
