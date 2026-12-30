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
variable {e o f c x y U V d m b T L : X}

/-- A chord or tangent reads the same form by multiplying its slope
    by the ordinate sum. At repetition the common line fixes the
    ordinate and contact supplies the comparison. -/
theorem bn_polar (w : rw_marked Q e o f M D P)
    (pt : BJPoint Q e o c x U) (other : BJPoint Q e o c y V)
    (left : BPLineAt Q e o d m b x U) (right : BPLineAt Q e o d m b y V)
    (test : ¬ SameRow Q x y ∨ BPContact Q e o m x U)
    (form : BNForm Q e o x y T) (sum : IntrinsicSum Q U V L) :
    am_mul Q e o m L T := by
  have grp := an_group w
  rcases hs_row_cases w x y with eq|ne
  · obtain ⟨r,s,yd,mr,sb⟩ := right
    have uv := bp_ordinate w left
      (show BPLineAt Q e o d m b x V from
        ⟨r,s,(ag_rows w (am_rev eq) am_refl am_refl).mp yd,mr,sb⟩)
    obtain ⟨_,_,_,_,x2,twice,triple,mU,dbl⟩ := test.resolve_left (fun no => no eq)
    obtain ⟨_,_,_,xy,xh,yy,kl⟩ := form
    have xx := (ag_rows w am_refl (am_rev eq) am_refl).mp xy
    have uk := grp.single twice (ag_distrib w xx x2 x2 xh)
    have al := am_congr w x2 yy eq eq
    have zT := grp.single ((ag_rows w uk al am_refl).mp triple) kl
    obtain ⟨_,mL,_⟩ := am_total w (ad_axis w mU) L
    have step := ag_distrib w ((ag_rows w am_refl (am_rev uv) am_refl).mp sum) mU mU mL
    exact am_move w mL am_refl am_refl (am_trans (grp.single step dbl) zT)
  obtain ⟨rx,_,_,_,xx,uu,ac⟩ := pt
  obtain ⟨ry,_,_,_,yy,vv,bc⟩ := other
  obtain ⟨g,xg⟩ := grp.reversible.onto x y
  obtain ⟨_,ug⟩ := grp.reversible.onto U V
  have mg := bp_line_gap w left right xg ug
  have ag := az_diff_axis w (zr_axis w rx) (zr_axis w ry) xg
  have ng : ¬ SameRow Q g o := fun go => ne ((rc_add_zero w go).mp xg)
  obtain ⟨_,gt,_⟩ := am_total w ag T
  obtain ⟨S,mL,_⟩ := am_total w (ad_axis w mg) L
  obtain ⟨_,gS,_⟩ := am_total w ag S
  have cubes := bp_swap w (bn_change w xx yy xg form gt) bc ac
  have squares := bp_square_gap w uu vv sum ug (am_compose w (aq_comm w mg ag) mL gS)
  exact am_move w mL am_refl am_refl ((am_cancel w ng gS gt).mpr
    (grp.cancel squares cubes am_refl))

#print axioms bn_polar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
