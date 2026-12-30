import BHSize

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


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

/-- Put the given representation onto an actual anchor chord.
    The sign of its cleared slope is left free. -/
theorem bh_prepare (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o)
    (pt : BJPoint Q e o c x U) (sq : BJTrace Q e o K L i p x)
    (size : BHSize Q e o n q x C) :
    ∃ r a b A B y V s m R l h,
      BHForm Q e o q a b A B C ∧ BGPair Q e o n c W k x U y V r s m R ∧
      am_mul Q e o B r A ∧ am_mul Q e o a b l ∧ am_mul Q e o l m h ∧
      (SameRow Q h C ∨ IntrinsicSum Q h C o) := by
  obtain ⟨r,a,b,A,B,xr,Br,form⟩ := size
  obtain ⟨ha,hb,_,na,_,_,aa,_⟩ := id form
  have nr := fun ro => aq_live w aa na na ((am_zero w Br).mpr (.inr ro))
  have live := fun uo => nr ((bp_blank w curve pt.1 pt.2.2 xr).mp uo)
  obtain ⟨y,V,r',s,m,R,pair⟩ := bg_anchor w kc lc hi hp pn two en curve nn qj Wn pt live
  have new := am_move w Br am_refl ((an_group w).single xr pair.2.2.2.1) am_refl
  obtain ⟨l,hl,ab⟩ := cd_mul w ha hb
  obtain ⟨h,lm,_⟩ := am_total w (cd_axis w hl) m
  exact ⟨r',a,b,A,B,y,V,s,m,R,l,h,form,pair,new,ab,lm,
    bh_slope w kc lc hi hp pn en curve form pair new ab lm sq⟩

theorem bh_size_count (size : BHSize Q e o n q x C) : rc_count Q e o C := by
  obtain ⟨_,_,_,_,_,_,_,form⟩ := size
  exact form.2.2.1

#print axioms bh_prepare
#print axioms bh_size_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
