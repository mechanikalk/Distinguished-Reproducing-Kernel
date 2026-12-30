import BHForm
import BGExchange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b h k l m n r s t u v A B C F M' N S T : X}

/-- Orient the root so its product with t is the unsigned gap.
    Reversing the gap changes the sign of the root only. -/
theorem bh_tangent_gap (w : rw_marked Q e o f M D P)
    (gap : BHGap Q e o S T N) (ru : ZRational Q e o u) (uu : am_mul Q e o u u v)
    (tu : am_mul Q e o t u F) (SF : IntrinsicSum Q S F T) :
    ∃ y, ZRational Q e o y ∧ am_mul Q e o y y v ∧ am_mul Q e o t y N := by
  have grp := an_group w
  rcases gap.2 with SN|TN
  · exact ⟨u,ru,uu,am_move w tu am_refl am_refl (grp.cancel SF SN am_refl)⟩
  obtain ⟨y,uy⟩ := grp.reversible.onto u o
  have rt := ad_axis w tu
  obtain ⟨_,ty,_⟩ := am_total w rt y
  have back := ro_back w SF (ag_distrib w uy tu ty (am_zero_right w rt))
  exact ⟨y,zr_neg w ru uy,bs_neg_sq w uu uy,
    am_move w ty am_refl am_refl (grp.cancel back TN am_refl)⟩

/-- Multiplication by A B sends the two chord distances to A² and
    k B². It sends their difference 2um to 2abC times a signed root
    of the tangent output distance. -/
theorem bh_tangent_scale (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (aa : am_mul Q e o a a A) (bb : am_mul Q e o b b B)
    (num : BHNum Q e o k A B N) (ab : am_mul Q e o a b l)
    (lC : am_mul Q e o l C M') (nM : am_mul Q e o n M' t)
    (Br : am_mul Q e o B r A) (rs : am_mul Q e o r s k)
    (rm : Aligned Q e m) (lm : am_mul Q e o l m h)
    (sign : SameRow Q h C ∨ IntrinsicSum Q h C o)
    (dist : BGDistance Q e o r s m v) :
    ∃ y, ZRational Q e o y ∧ am_mul Q e o y y v ∧ am_mul Q e o t y N := by
  obtain ⟨S,R,T,AA,BB,kR,gap⟩ := num
  obtain ⟨H,AB,_⟩ := am_total w (ad_axis w AA) B
  have ll := rr_square_product w aa bb ab AB
  have Hr := am_compose w AB Br AA
  have Rr := am_compose w BB Br (aq_comm w AB (ad_axis w BB))
  have Hs := am_compose w Rr rs (aq_comm w kR (am_closed w BB (ad_axis w BB)))
  obtain ⟨u,p,g,ru,uu,um,pp,rg⟩ := dist
  obtain ⟨J,lp,_⟩ := am_total w (ad_axis w lm) p
  have hu := am_compose w lm (aq_comm w um rm) lp
  have change : ∃ y, ZRational Q e o y ∧ am_mul Q e o y y v ∧ am_mul Q e o C y J := by
    rcases sign with eq|opp
    · exact ⟨u,ru,uu,am_move w hu eq am_refl am_refl⟩
    obtain ⟨y,uy⟩ := (an_group w).reversible.onto u o
    exact ⟨y,zr_neg w ru uy,bs_neg_sq w uu uy,
      signed_product_cancel w (ad_axis w hu) (ad_axis w uu) hu
        (show hs_sign Q o false h C from opp) (show hs_sign Q o false u y from uy)⟩
  obtain ⟨_,ry,yy,Cy⟩ := change
  obtain ⟨_,lJ,_⟩ := am_total w (ad_axis w lm) J
  have Hp := am_compose w ll lp lJ
  obtain ⟨_,Hg,_⟩ := am_total w (ad_axis w Hp) g
  have twice := (ri_double w two).mpr (ag_distrib w pp Hp Hp Hg)
  exact bh_tangent_gap w gap ry yy (am_compose w nM (am_compose w lC Cy lJ) twice)
    (ag_distrib w rg Hr Hg Hs)

#print axioms bh_tangent_gap
#print axioms bh_tangent_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
