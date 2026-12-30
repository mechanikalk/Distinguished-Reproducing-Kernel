import BNCube

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a d g h j k l n p F H L R : X}

/-- For g=l+1 and k=2l+1 the square gaps are g²−1=l(l+2)
    and k²−1=4lg. Thus gk² = 4(l+2)l² + (4l+g). -/
theorem bn_expand (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (nn : am_mul Q e o n n j)
    (le : IntrinsicSum Q l e g) (ge : IntrinsicSum Q g e a)
    (dbl : IntrinsicSum Q l l H) (He : IntrinsicSum Q H e k)
    (jl : am_mul Q e o j l d) (dg : IntrinsicSum Q d g h)
    (ja : am_mul Q e o j a p) (ll : am_mul Q e o l l L)
    (pL : am_mul Q e o p L R) (Rh : IntrinsicSum Q R h F) :
    ∃ u, am_mul Q e o k k u ∧ am_mul Q e o g u F := by
  have grp := an_group w
  have al := ad_axis w ll
  have ag := an_sum_axis w al am_unit le
  have aa := an_sum_axis w ag am_unit ge
  have ad := am_closed w jl al
  have ak := an_sum_axis w (an_sum_axis w al al dbl) am_unit He
  obtain ⟨G,gg,_⟩ := am_total w ag g
  obtain ⟨T,la,_⟩ := am_total w al a
  have eT := bp_square_gap w am_one_left gg (an_swap w ge) (an_swap w le) la
  have dT := aq_quad w ja ll jl (aq_comm w la aa) pL
  obtain ⟨v,dG,_⟩ := am_total w ad G
  have Rd := ag_distrib w (an_swap w eT) dT (am_one_right w ad) dG
  obtain ⟨S,sum⟩ := grp.reversible.toProbeSum.total g g
  have ke := defect_assoc w He two (bp_grid w le le sum dbl two)
  obtain ⟨_,lg,_⟩ := am_total w al g
  obtain ⟨y,dy,_⟩ := am_total w ad g
  have HS := aq_quad w nn lg ((ri_double w two).mpr dbl)
    ((ri_double w two).mpr sum) (bhc_assoc w jl lg dy)
  obtain ⟨u,kk,_⟩ := am_total w ak k
  have ey := bp_square_gap w am_one_left kk (an_swap w ke) (an_swap w He) HS
  obtain ⟨_,gu,_⟩ := am_total w ag u
  have gy := aq_comm w (am_compose w dy gg dG) ag
  have vg := ag_distrib w (an_swap w ey) gy (am_one_right w ag) gu
  exact ⟨u,kk,am_move w gu am_refl am_refl (grp.single (az_rotate w Rd dg vg) Rh)⟩

#print axioms bn_expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
