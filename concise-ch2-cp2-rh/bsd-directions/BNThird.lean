import BNLine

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

/-- A rational slope and intercept exist even when a line uses
    another representative. At repetition use the first ordinate. -/
theorem bn_third (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (Wd : IntrinsicSum Q W d o) (anchor : BJPoint Q e o c W o)
    (pt : BJPoint Q e o c x U) (other : BJPoint Q e o c y V)
    (xr : IntrinsicSum Q x d r) (ys : IntrinsicSum Q y d s) (zt : IntrinsicSum Q z d t)
    (nW : ¬ SameRow Q W o) (third : BJThird Q e o d x U y V z) (st : am_mul Q e o s t k) :
    (∃ a, am_mul Q e o r k a ∧ BPSquare Q e o a) ∧
      (SameRow Q r o → ∃ h, am_mul Q e o W W h ∧ am_mul Q e o q h k) := by
  have grp := an_group w
  have rd := zr_neg w anchor.1 Wd
  obtain ⟨p,l,u,xy,lz,pp,cases'⟩ := third
  rcases cases' with ⟨ne,b,first,second⟩|⟨eq,contact⟩
  · obtain ⟨m,a,rm,ra,left,right,all⟩ := bp_slope w rd pt.1 pt.2.1 other.1 other.2.1 ne
    have mp := (all p b first second).1
    exact bn_line w two en Wd anchor pt other xr ys zt rm ra left right (.inl ne)
      xy lz (am_move w pp (am_rev mp) (am_rev mp) am_refl) st
  have smooth : ¬ FibreSingular Q e o c := by
    intro sing
    have co := (fibre_singular w).mp sing
    obtain ⟨_,_,_,_,wc,oo,add⟩ := anchor
    have wo := (hs_cube_zero w wc).mp (am_trans ((rc_add_zero w co).mp add)
      ((am_zero w oo).mpr (.inl am_refl)))
    exact nW wo
  have live := bp_contact_live w smooth pt.2.2 contact
  obtain ⟨m,rm,hit,uniq⟩ := bp_slope_contact w pt.1 pt.2.1 live
  obtain ⟨T,mr,_⟩ := am_total w (zr_axis w rm) r
  obtain ⟨b,tb⟩ := grp.reversible.onto T U
  have rb := zr_sub w pt.2.1 (zr_mul w rm (zr_add w pt.1 rd xr) mr) tb
  have left : BPLineAt Q e o d m b x U := ⟨r,T,xr,mr,tb⟩
  have pm := am_rev (uniq p contact)
  exact bn_line w two en Wd anchor pt pt xr ((ag_rows w (am_rev eq) am_refl am_refl).mp ys)
    zt rm rb left left (.inr hit) ((ag_rows w am_refl (am_rev eq) am_refl).mp xy) lz
    (am_move w pp pm pm am_refl) st

#print axioms bn_third
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
