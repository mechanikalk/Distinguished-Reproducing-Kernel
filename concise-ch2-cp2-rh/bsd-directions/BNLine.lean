import BNResidual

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

/-- This simultaneous product test also determines the answer
    at a zero first distance. It uses the line at its actual slope. -/
theorem bn_line (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (Wd : IntrinsicSum Q W d o) (anchor : BJPoint Q e o c W o)
    (pt : BJPoint Q e o c x U) (other : BJPoint Q e o c y V)
    (xr : IntrinsicSum Q x d r) (ys : IntrinsicSum Q y d s) (zt : IntrinsicSum Q z d t)
    (rm : ZRational Q e o m) (rb : ZRational Q e o b)
    (left : BPLineAt Q e o d m b x U) (right : BPLineAt Q e o d m b y V)
    (test : ¬ SameRow Q x y ∨ BPContact Q e o m x U)
    (xy : IntrinsicSum Q x y l) (lz : IntrinsicSum Q l z u) (mm : am_mul Q e o m m u)
    (st : am_mul Q e o s t k) :
    (∃ a, am_mul Q e o r k a ∧ BPSquare Q e o a) ∧
      (SameRow Q r o → ∃ h, am_mul Q e o W W h ∧ am_mul Q e o q h k) := by
  have grp := an_group w
  have wr := an_swap w (ro_back w xr (an_swap w Wd))
  have ws := an_swap w (ro_back w ys (an_swap w Wd))
  have wt := an_swap w (ro_back w zt (an_swap w Wd))
  obtain ⟨A,first⟩ := bn_form w (zr_axis w pt.1) (zr_axis w anchor.1)
  obtain ⟨B,second⟩ := bn_form w (zr_axis w pt.1) (zr_axis w other.1)
  obtain ⟨L,uv⟩ := grp.reversible.toProbeSum.total U V
  have mL := bn_polar w pt other left right test second uv
  obtain ⟨_,_,xr',mr',eb⟩ := left
  obtain ⟨_,_,ys',ms',fb⟩ := right
  have mr := am_move w mr' am_refl (grp.single xr' xr) am_refl
  have ms := am_move w ms' am_refl (grp.single ys' ys) am_refl
  have au := am_closed w mm (zr_axis w rm)
  obtain ⟨R,ur,_⟩ := am_total w au r
  obtain ⟨H,us,_⟩ := am_total w au s
  obtain ⟨_,ah,bk⟩ := bn_gap w first second ws xy lz wt (aq_comm w us (ad_axis w st)) st
  obtain ⟨v,mb,_⟩ := am_total w (zr_axis w rm) b
  obtain ⟨j,vv⟩ := grp.reversible.toProbeSum.total v v
  obtain ⟨_,rj⟩ := grp.reversible.toProbeSum.total R j
  have nk := bn_residual w mm mb vv mr ms eb fb uv mL ur us rj ah bk
  obtain ⟨a,bb,_⟩ := am_total w (zr_axis w rb) b
  have ar := az_diff_axis w (zr_axis w anchor.1) (zr_axis w pt.1) wr
  obtain ⟨_,ra,_⟩ := am_total w ar A
  have rk := (bp_line w mr eb (zr_axis w rb) mm mb vv bb ur rj nk ra ar).mp
    (bn_value w anchor pt first wr ra)
  refine ⟨⟨a,rk,b,rb,bb⟩,?_⟩
  intro ro
  have bo := ((am_zero w bb).mp ((am_zero w rk).mpr (.inl ro))).elim (fun h => h) (fun h => h)
  have ka := bn_zero w ro bo mb vv ur rj nk
  have Wx := (rc_add_zero w ro).mp wr
  obtain ⟨_,_,h,A1,A2,ww,A3⟩ := first
  have diag : BNForm Q e o W W A :=
    ⟨_,_,h,(ag_rows w (am_rev Wx) am_refl am_refl).mp A1,
      am_move w A2 (am_rev Wx) am_refl am_refl,ww,A3⟩
  exact ⟨h,ww,am_move w (bn_diagonal w two en diag ww) am_refl am_refl (am_rev ka)⟩

#print axioms bn_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
