import BNCube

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

theorem bn_flip (w : rw_marked Q e o f M D P) (form : BNForm Q e o h l F) :
    BNForm Q e o l h F := by
  obtain ⟨s,_,_,hs,hs',ll,add⟩ := form
  have ah := ad_axis w hs'
  have al := ad_axis w ll
  obtain ⟨H,h2,_⟩ := am_total w ah h
  obtain ⟨_,prod,_⟩ := am_total w ah l
  obtain ⟨v,ls,_⟩ := am_total w al s
  have fst := ag_distrib w hs h2 prod hs'
  have snd := ag_distrib w (an_swap w hs) ll (aq_comm w prod al) ls
  exact ⟨s,v,H,an_swap w hs,ls,h2,bp_swap w (an_swap w fst) add (an_swap w snd)⟩

/-- The distance from a blank ordinate multiplied by the
    corresponding form is the square of the actual ordinate. -/
theorem bn_value (w : rw_marked Q e o f M D P)
    (anchor : BJPoint Q e o c W o) (pt : BJPoint Q e o c x U)
    (form : BNForm Q e o x W A) (wr : IntrinsicSum Q W r x)
    (ra : am_mul Q e o r A T) : am_mul Q e o U U T := by
  obtain ⟨_,_,_,_,ww,oo,add⟩ := anchor
  obtain ⟨_,_,_,_,xx,uu,sum⟩ := pt
  have gap := bn_change w ww xx wr (bn_flip w form) ra
  have zero := (am_zero w oo).mpr (.inl am_refl)
  have eq := (rc_add_zero w zero).mp (an_swap w (bp_swap w gap sum add))
  exact am_move w uu am_refl am_refl (am_rev eq)

#print axioms bn_flip
#print axioms bn_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
