import RHJointLine

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- Opposite cubic readings. With a = 1+z, b = 1-z,
    D = z² and t = 2, the sum of the cubes is t + 6D. -/
theorem joint_even (w : rw_marked Q e o f M D P)
    (ez : IntrinsicSum Q e z a) (bz : IntrinsicSum Q b z e)
    (ar : hs_cube Q e o a r) (bs : hs_cube Q e o b s) (rs : IntrinsicSum Q r s C)
    {D' : X} (zz : am_mul Q e o z z D') (two : IntrinsicSum Q e e t)
    (three : IntrinsicSum Q t e n) (six : IntrinsicSum Q n n h) :
    ∃ x, am_mul Q e o h D' x ∧ IntrinsicSum Q t x C := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨A,aa,ac⟩ := ar
  obtain ⟨B,bb,bc⟩ := bs
  have rz := ad_axis w zz
  obtain ⟨za,ma,_⟩ := am_total w rz a
  obtain ⟨zb,mb,_⟩ := am_total w rz b
  obtain ⟨p,zp⟩ := add z z
  obtain ⟨c,ec⟩ := add e D'
  have ax := ag_distrib w ez (am_one_right w rz) zz ma
  have bx := ag_distrib w bz mb zz (am_one_right w rz)
  have ca := raq_medial w ez (an_swap w ax) ec zp (ad_right w g ez am_one_left ma aa)
  obtain ⟨l,lz⟩ := add z zb
  have bl := az_rotate w (ad_right w g bz bb mb am_one_left) (an_swap w lz) bz
  have lp := defect_assoc w lz bx zp
  have cb := az_rotate w bl lp ec
  obtain ⟨F,cc⟩ := add c c
  have ab := defect_assoc w ca (an_swap w cb) cc
  obtain ⟨G,pp⟩ := add p p
  have bg := az_rotate w cb pp ca
  obtain ⟨U,mu,_⟩ := am_total w rz A
  obtain ⟨V,mv,_⟩ := am_total w rz B
  obtain ⟨Y,mp,_⟩ := am_total w rz p
  obtain ⟨Z,mg,_⟩ := am_total w rz G
  have vu := ag_distrib w bg mv mg mu
  have au := ad_right w g ez am_one_left mu ac
  have sv := ad_right w g bz bc mv am_one_left
  obtain ⟨_,rb⟩ := add r B
  have cv := defect_assoc w rs sv rb
  have fu := an_swap w (az_rotate w (an_swap w au) ab rb)
  have fz := az_difference w (an_swap w fu) (an_swap w cv) vu
  have dd := ag_distrib w zp zz zz mp
  have yy := ag_distrib w pp mp mp mg
  have ty := raq_medial w ec ec two dd cc
  obtain ⟨x,yz⟩ := add Y Z
  have rt := an_sum_axis w am_unit am_unit two
  have rn := an_sum_axis w rt am_unit three
  obtain ⟨_,td,_⟩ := am_total w rt D'
  obtain ⟨_,nd,_⟩ := am_total w rn D'
  obtain ⟨_,hd,_⟩ := am_total w (an_sum_axis w rn rn six) D'
  have td' := am_move w td am_refl am_refl (g.single (ad_right w g two am_one_left am_one_left td) dd)
  have yn := ad_right w g (an_swap w three) am_one_left td' nd
  have xx := raq_medial w dd yy yn yn yz
  exact ⟨x,am_move w hd am_refl am_refl (g.single (ad_right w g six nd nd hd) xx),
    az_rotate w ty yz fz⟩

#print axioms joint_even
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
