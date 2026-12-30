import ThermalCoupledAt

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

/-- Every direct four-factor entropy interval measures the same
    displacement from twice the unit. Its gap is twice the correction
    of one measured pair reading. -/
theorem thermal_entropy_displacement (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k) (ra : am_mul Q e o r a e)
    (sb : am_mul Q e o s b a) (sh : am_mul Q e o s h k) :
    ∃ g, IntrinsicSum Q b b g ∧ IntrinsicSum Q g h r := by
  have rs := ad_axis w sh
  obtain ⟨z,sr,_⟩ := am_total w rs r
  have ss := ag_distrib w two (am_one_right w rs) (am_one_right w rs) sr
  have ke := (rc_add_step w three (an_swap w five)).mp ss
  obtain ⟨g,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  obtain ⟨_,sg,_⟩ := am_total w rs g
  have se := am_move w sg am_refl am_refl ((an_group w).single
    (ag_distrib w bb sb sb sg) ((ri_double w two).mp ra))
  obtain ⟨y,gh⟩ := (an_group w).reversible.toProbeSum.total g h
  obtain ⟨_,sy,_⟩ := am_total w rs y
  have ps := ro_rise w (ro_rise w (ro_unit w).1 (ro_unit w) two).1 (ro_unit w) three
  have yr := (am_cancel w ps.2 sy sr).mpr ((an_group w).single (ag_distrib w gh se sh sy) (an_swap w ke))
  exact ⟨g,bb,(ag_rows w am_refl am_refl yr).mp gh⟩

/-- An independent test for a pair count c using only the interval
    weight W, the entropy displacement h and two copies of the unit. -/
theorem thermal_entropy_corrects (w : rw_marked Q e o f M D P)
    (bb : IntrinsicSum Q b b g) (gh : IntrinsicSum Q g h r)
    (ww : IntrinsicSum Q W W i) (cc : IntrinsicSum Q c c j) :
    IntrinsicSum Q W b c ↔ ∃ t, IntrinsicSum Q i r t ∧ IntrinsicSum Q j h t := by
  obtain ⟨u,wb⟩ := (an_group w).reversible.toProbeSum.total W b
  obtain ⟨v,uu⟩ := (an_group w).reversible.toProbeSum.total u u
  have ig := raq_medial w wb wb ww bb uu
  obtain ⟨z,vh⟩ := (an_group w).reversible.toProbeSum.total v h
  have iz := az_rotate w ig gh vh
  constructor
  · intro wc
    have uc := (an_group w).single wb wc
    have vj := (an_group w).single ((ag_rows w uc uc am_refl).mp uu) cc
    exact ⟨z,iz,(ag_rows w vj am_refl am_refl).mp vh⟩
  rintro ⟨t,it,jh⟩
  have zt := (an_group w).single iz it
  have vj := (an_group w).cancel (an_swap w ((ag_rows w am_refl am_refl zt).mp vh))
    (an_swap w jh) am_refl
  exact (ag_rows w am_refl am_refl (ri_half_unique w uu cc vj)).mp wb

#print axioms thermal_entropy_displacement
#print axioms thermal_entropy_corrects
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
