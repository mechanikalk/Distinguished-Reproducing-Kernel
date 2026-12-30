import QuatGenerators
import QuatRing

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
variable {A B C D₁ E F G H I J K L N R S T U V W Y Z : X}

/-- The first coefficient is reflected in the fixed axis and the
    perpendicular coefficient is negated. -/
def QuatStar (Q : X → X → Prop) (e o a b c d : X) : Prop :=
  am_star Q e o a c ∧ IntrinsicSum Q b d o

theorem quat_star_product (w : rw_marked Q e o f M D P)
    (prod : QuatMul Q e o a b c d u v)
    (left : QuatStar Q e o a b A B) (right : QuatStar Q e o c d C E)
    (result : QuatStar Q e o u v U V) : QuatMul Q e o C E A B U V := by
  obtain ⟨ra,rb,_,rd,_⟩ := quat_mul_axes w prod
  obtain ⟨g,h,p,q,r,s,cg,dh,ac,bh,ad,bg,uq,rs⟩ := prod
  have law := an_group w
  have rA := am_star_axis w (am_star_rev w left.1)
  have rC := am_star_axis w (am_star_rev w right.1)
  have rE := az_diff_axis w rd (am_null w) right.2
  obtain ⟨l,rl,bl,_⟩ := am_star_total w rb
  obtain ⟨k,lk,_⟩ := law.inverse l
  have bk := hs_sign_star (sign := false) w bl left.2 lk
  obtain ⟨m,ac',_⟩ := am_total w rA C
  obtain ⟨n,ld,_⟩ := am_total w rl d
  have pm := ac_star_product w left.1 right.1 ac ac'
  have qn := ac_star_product w bl (am_star_rev w dh) bh ld
  obtain ⟨j,en,_⟩ := law.inverse e
  have jj := (an_left w en).mpr (an_swap w en)
  have ek := aq_quad w jj (aq_comm w ld rd) ((an_left w en).mpr right.2)
    ((an_left w en).mpr lk) (am_one_left (x:=n))
  obtain ⟨z,unz⟩ := law.reversible.toProbeSum.total U n
  have zm := am_star_congr w (ap_star_add w result.1 qn uq unz) pm am_refl
  obtain ⟨i,cb,_⟩ := am_total w rC B
  obtain ⟨t,ea,_⟩ := am_total w rE a
  have bc := am_move w bg am_refl (am_star_congr w cg right.1 am_refl) am_refl
  have si := ag_distrib w left.2 (aq_comm w bc rC) cb (am_zero_right w rC)
  have rt := ad_right w law right.2 (aq_comm w ad rd) ea am_zero_left
  obtain ⟨l',it⟩ := law.reversible.toProbeSum.total i t
  have lv := an_unique w (raq_neg_add w si rt (an_swap w rs) it) result.2
  exact ⟨a,k,m,n,i,t,am_star_rev w left.1,bk,aq_comm w ac' rC,ek,cb,ea,
    (ag_rows w am_refl am_refl zm).mp unz,(ag_rows w am_refl am_refl lv).mp it⟩

theorem quat_inverse_unique (w : rw_marked Q e o f M D P)
    (left : QuatMul Q e o a b c d e o) (right : QuatMul Q e o c d g h e o) :
    SameRow Q a g ∧ SameRow Q b h := by
  obtain ⟨ra,rb,_⟩ := quat_mul_axes w left
  obtain ⟨_,_,rg,rh,_⟩ := quat_mul_axes w right
  exact quat_mul_unique w (quat_mul_unit w ra rb).2
    ((quat_mul_assoc w left right).mp (quat_mul_unit w rg rh).1)

#print axioms QuatStar
#print axioms quat_star_product
#print axioms quat_inverse_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
