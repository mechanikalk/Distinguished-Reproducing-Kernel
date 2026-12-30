import ThermalBisection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The two square corrections add to twice the original gap
    plus its square. The equality uses g = r q = r - q. -/
theorem thermal_gap_squares (w : rw_marked Q e o f M D P)
    (rq : am_mul Q e o r q g) (qg : IntrinsicSum Q q g r)
    (qq : am_mul Q e o q q a) (rr : am_mul Q e o r r b)
    (twice : IntrinsicSum Q g g t) (ab : IntrinsicSum Q a b c)
    (gg : am_mul Q e o g g j) : IntrinsicSum Q t j c := by
  obtain ⟨m,gm,_⟩ := am_total w (ad_axis w gg) q
  obtain ⟨n,gn,_⟩ := am_total w (ad_axis w gg) r
  have am := ad_right w (an_group w) qg qq gm rq
  have ng := an_swap w (ad_right w (an_group w) qg (aq_comm w rq (ad_axis w qq)) gn rr)
  have mj := ag_distrib w qg gm gg gn
  obtain ⟨s,gj⟩ := (an_group w).reversible.toProbeSum.total g j
  have an := az_rotate w am mj gj
  have sg := thermal_regroup w an ng ab
  exact thermal_regroup w twice gj (an_swap w sg)

/-- An equal split gives the exact gap recurrence. If the factor
    has gap g, the original gap is 4g+g². -/
theorem thermal_radial_gap_double (w : rw_marked Q e o f M D P)
    (cell : RadialCell Q e o H A B) (half : RadialCell Q e o h q r)
    (hh : am_mul Q e o h h H) (qg : IntrinsicSum Q q g r) (ag : IntrinsicSum Q A G B) :
    ∃ t u j, IntrinsicSum Q g g t ∧ IntrinsicSum Q t t u ∧
      am_mul Q e o g g j ∧ IntrinsicSum Q u j G ∧ ro_real_square Q e o j := by
  obtain ⟨a,b,i,k,l,m,prod,qq,rr,ql,rm,ai,mk,_,_⟩ := thermal_cell_product w half half hh
  obtain ⟨aA,bB⟩ := thermal_cell_same w prod cell
  have al := (ag_rows w aA am_refl am_refl).mp ai
  have mb := (ag_rows w am_refl am_refl bB).mp mk
  obtain ⟨_,_,_,_,_,g',rg,qg',ng'⟩ := thermal_cell_read w half
  have same := (an_group w).cancel qg' qg am_refl
  have ng := ro_transport w ng' same
  obtain ⟨t,gt⟩ := (an_group w).reversible.toProbeSum.total g g
  obtain ⟨u,tu⟩ := (an_group w).reversible.toProbeSum.total t t
  obtain ⟨j,gg,_⟩ := am_total w (am_star_axis w (ro_self w ng)) g
  obtain ⟨c,ik⟩ := (an_group w).reversible.toProbeSum.total i k
  have tj := thermal_gap_squares w (am_move w rg am_refl am_refl same) qg qq rr gt ik gg
  have lt := raq_medial w qg qg ql gt rm
  obtain ⟨z,ti⟩ := (an_group w).reversible.toProbeSum.total t i
  have az := az_rotate w al (an_swap w ti) lt
  have zk := az_difference w mb ag az
  have tc := az_rotate w ti ik (an_swap w zk)
  exact ⟨t,u,j,gt,tu,gg,thermal_regroup w tu tj tc,ro_product w ng ng gg⟩

#print axioms thermal_gap_squares
#print axioms thermal_radial_gap_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
