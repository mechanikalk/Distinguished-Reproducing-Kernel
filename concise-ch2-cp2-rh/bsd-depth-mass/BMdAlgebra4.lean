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

/-- Recover the comparison at the smaller cutoff by cancelling
    the same adU on both sides and the positive factor r. -/
theorem bmd_algebra_cancel (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (ha : rc_count Q e o a)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hd : rc_count Q e o d) (hq : rc_count Q e o q)
    (hU : rc_count Q e o U) (hV : rc_count Q e o V)
    (jr : am_mul Q e o j r m) (ad : am_mul Q e o a d n)
    (aq : am_mul Q e o a q k) (mn : IntrinsicSum Q m n i)
    (ik : Within Q e o i k)
    (qu : am_mul Q e o q U g) (du : am_mul Q e o d U y)
    (rv : am_mul Q e o r V t) (ty : IntrinsicSum Q t y s)
    (gs : Within Q e o g s)
    (ju : am_mul Q e o j U x) (av : am_mul Q e o a V z) :
    Within Q e o x z := by
  have hx := count_mul w hj hU ju
  have hz := count_mul w ha hV av
  obtain ⟨b,_,rx⟩ := cd_mul w hr hx
  obtain ⟨c,_,rz⟩ := cd_mul w hr hz
  have hn := count_mul w ha hd ad
  have hi := count_add w (count_mul w hj hr jr) hn mn
  have hk := count_mul w ha hq aq
  obtain ⟨v,_,nu⟩ := cd_mul w hn hU
  obtain ⟨u,ui,_⟩ := am_total w (cd_axis w hU) i
  obtain ⟨l,uk,_⟩ := am_total w (cd_axis w hU) k
  obtain ⟨p,as',_⟩ := am_total w (cd_axis w ha) s
  have mu := am_compose w (aq_comm w jr (cd_axis w hr)) ju rx
  have bv := ad_right w (an_group w) mn mu nu (aq_comm w ui (cd_axis w hi))
  have cv := ag_distrib w ty (packet_commute w rv av rz) (bhc_assoc w ad du nu) as'
  have ag := bhc_assoc w aq qu (aq_comm w uk (cd_axis w hk))
  exact be_order w hr nr hx hz rx rz
    (be_skip w bv cv (within_trans w (be_mono w hU ik ui uk) (be_mono w ha gs ag as')))

#print axioms bmd_algebra_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
