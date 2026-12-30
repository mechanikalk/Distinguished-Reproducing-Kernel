import BGSource
import BSIntercept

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- When the abscissa is unchanged, negating the ordinate and
    the tangent slope together preserves contact and the output. -/
theorem bg_vertical (w : rw_marked Q e o f M D P)
    (src : BGSource Q e o c x U z) (pt : BJPoint Q e o c y V) (same : SameRow Q x y) :
    BGSource Q e o c y V z := by
  obtain ⟨⟨_,rU,first⟩,h,l,v,⟨A,B,C,t,sq,add,sum,hu,tt⟩,xx,lz,hh⟩ := src
  obtain ⟨_,_,⟨_,yy,cube⟩,vv,law⟩ := id pt.2.2
  have back : FibrePoint Q e o c x V :=
    ⟨_,_,⟨_,am_move w yy (am_rev same) (am_rev same) am_refl,
      am_move w cube (am_rev same) am_refl am_refl⟩,vv,law⟩
  have sq' := am_move w sq same same am_refl
  have step := (ag_rows w same same am_refl).mp xx
  rcases (bsd_vertical w first).mp back with eq|opp
  · exact ⟨pt,h,l,v,⟨A,B,C,t,sq',add,sum,am_move w hu am_refl eq am_refl,tt⟩,step,lz,hh⟩
  obtain ⟨g,hg,_⟩ := (an_group w).inverse h
  have gv := signed_product_cancel w (ad_axis w hh) (zr_axis w rU) hu
    (show hs_sign Q o false h g from hg) (show hs_sign Q o false U V from opp)
  exact ⟨pt,g,l,v,⟨A,B,C,t,sq',add,sum,gv,tt⟩,step,lz,bs_neg_sq w hh hg⟩

/-- Both ordinate rows are realized and distinct. -/
def BGBoth (Q : X → X → Prop) (e o c x U z : X) : Prop :=
  BGSource Q e o c x U z ∧ ∃ V, IntrinsicSum Q U V o ∧ ¬ SameRow Q U V ∧
    BGSource Q e o c x V z ∧
    ∀ Y, BJPoint Q e o c x Y → SameRow Q Y U ∨ SameRow Q Y V

theorem bg_both (w : rw_marked Q e o f M D P) (smooth : ¬ FibreSingular Q e o c)
    (src : BGSource Q e o c x U z) : BGBoth Q e o c x U z := by
  have grp := an_group w
  have live := bg_live w smooth src
  obtain ⟨V,uv,_⟩ := grp.inverse U
  have ne := fun eq => live (ri_half_unique w ((ag_rows w am_refl (am_rev eq) am_refl).mp uv)
    (grp.reversible.toProbeSum.zero (ra_origin w) o).1 am_refl)
  have test := fun Y => bsd_vertical (v:=Y) w src.1.2.2
  have other : BJPoint Q e o c x V := ⟨src.1.1,zr_neg w src.1.2.1 uv,(test V).mpr (.inr uv)⟩
  refine ⟨src,V,uv,ne,bg_vertical w src other am_refl,?_⟩
  intro Y pt
  rcases (test Y).mp pt.2.2 with eq|opp
  · exact .inl (am_rev eq)
  exact .inr (an_unique w opp uv)

#print axioms bg_vertical
#print axioms BGBoth
#print axioms bg_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
