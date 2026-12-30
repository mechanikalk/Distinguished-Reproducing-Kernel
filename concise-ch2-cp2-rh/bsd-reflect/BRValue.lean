import BRSlope
import BRScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- The ordinate and the slope are tied by the actual distance
    F = d + d. No rationality of the proposed slope is assumed. -/
theorem br_value (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (nn : am_mul Q e o n n j)
    (old : hs_cube Q e o n c) (seed : BJPoint Q e o c n j)
    (hd : ZRational Q e o d) (nd : ¬ SameRow Q d o) (cube : hs_cube Q e o d k)
    (hn : am_mul Q e o h n d) (dd : IntrinsicSum Q d d F) (Fr : am_mul Q e o F r Y) :
    BJPoint Q e o k d Y ↔ ZRational Q e o r ∧ am_mul Q e o r r h := by
  have nf := (ri_double w two).mpr dd
  have dn := aq_comm w nf (zr_axis w hd)
  have hj := bhc_assoc w hn nn dn
  have nh := fun ho => nd ((am_zero w hn).mpr (.inl ho))
  constructor
  · intro pt
    have nF := aq_live w nf (ri_two_live w two) nd
    have hr := bp_div w (zr_add w hd hd dd) pt.2.1 nF Fr
    obtain ⟨s,t,u,_,_,ss,su,tn,uj⟩ := br_slope w two nn hd nd cube pt
    have tj := bhc_assoc w tn nn dn
    have sf := bhc_assoc w su tj uj
    have sr := ho_cancel w nF sf (aq_comm w Fr (zr_axis w hr))
    exact ⟨hr,am_move w ss sr sr (ho_cancel w (ri_two_live w two) tn hn)⟩
  rintro ⟨hr,rr⟩
  obtain ⟨b,rh,_⟩ := am_total w (zr_axis w hr) h
  have nr := fun ro => nh ((am_zero w rr).mpr (.inl ro))
  have ch : BRScale Q e o n c d k r h b := ⟨hr,nr,rr,rh,hn,old,cube⟩
  exact br_send w ch hn (am_compose w rh hj (aq_comm w Fr (zr_axis w hr))) seed

#print axioms br_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
