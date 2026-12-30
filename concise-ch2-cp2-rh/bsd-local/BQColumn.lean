import BHReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d p q r x y z F T : X}

/-- One step from the identity has trace 1 + p + z and first
    coefficient 1 for every aligned input p. -/
theorem bq_column (w : rw_marked Q e o f M D P)
    (rp : Aligned Q e p) (rz : Aligned Q e z)
    (ep : IntrinsicSum Q e p q) (qz : IntrinsicSum Q q z T) :
    HVAt Q (HVNext Q e o (HVId e o) p) z z T e := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨u,pz⟩ := grp.reversible.toProbeSum.total p z
  have left : HVDelta Q e o z z p e o o o u z e e :=
    ⟨⟨z,p,am_one_right w rz,(zero z).1,am_one_right w rp,pz⟩,
      e,(zero e).1,second_start w rz rp⟩
  have right : HVDelta Q e o z z p o e o o e e o o :=
    ⟨second_start w rz rp,o,(zero o).1,
      o,o,am_zero_right w rz,(zero o).1,am_zero_right w rp,(zero o).1⟩
  exact ⟨u,z,e,e,e,e,o,o,
    ⟨e,o,o,e,o,o,o,o,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,left,right⟩,
    an_swap w (az_rotate w ep pz qz),(zero e).2⟩

/-- Subtracting d on both diagonals gives area F exactly when
    F + d T = p + d². This includes zero shifts and zero areas. -/
theorem bq_shift (w : rw_marked Q e o f M D P)
    (rp : Aligned Q e p) (rz : Aligned Q e z)
    (ep : IntrinsicSum Q e p q) (qz : IntrinsicSum Q q z T)
    (rd : Aligned Q e d) (dd : am_mul Q e o d d x)
    (dT : am_mul Q e o d T y) (px : IntrinsicSum Q p x r) :
    BIShift Q e o (HVNext Q e o (HVId e o) p) z d F ↔ IntrinsicSum Q F y r := by
  have grp := an_group w
  obtain ⟨u,h,v,g,U,H,V,G,path,tr,_⟩ := bq_column w rp rz ep qz
  obtain ⟨u₀,h₀,v₀,g₀,_,_,_,_,⟨eu,oh,ov,eg,_⟩,one,two⟩ := id path
  subst u₀ h₀ v₀ g₀
  have old : Area Q e o e o o e e :=
    ⟨e,o,am_one_left,am_zero_left,(grp.reversible.toProbeSum.zero (ra_origin w) e).1⟩
  have law : ∀ J, BIShift Q e o (HVNext Q e o (HVId e o) p) z d J →
      IntrinsicSum Q J y r := by
    rintro J ⟨_,_,_,_,_,_,_,_,_,_,
      ⟨u₁,h₁,v₁,g₁,_,_,_,_,⟨eu',oh',ov',eg',_⟩,left,right⟩,first,last,area⟩
    subst u₁ h₁ v₁ g₁
    have uu := (hj_step_unique w one.1 left.1 am_refl am_refl).1
    have gg := (hj_step_unique w two.1 right.1 am_refl am_refl).2
    have base := area_step w am_unit (am_null w) (am_null w) am_unit left.1 right.1 old
      (am_one_right w rp)
    exact bi_polynomial w rd ((ag_rows w uu gg am_refl).mp tr) first last base area dd dT px
  refine ⟨law F,?_⟩
  intro Fy
  have ru := (norm_step_axes w am_unit (am_null w) one.1).1
  have rv := (norm_step_axes w (am_null w) am_unit two.1).1
  obtain ⟨a,da⟩ := grp.reversible.onto d u
  obtain ⟨b,db⟩ := grp.reversible.onto d g
  obtain ⟨l,ab,_⟩ := am_total w (az_diff_axis w rd ru da) b
  obtain ⟨k,vh,_⟩ := am_total w rv h
  obtain ⟨J,kJ⟩ := grp.reversible.onto k l
  have area : Area Q e o a h v b J := ⟨l,k,ab,vh,kJ⟩
  have Jy := law J ⟨u,h,v,g,U,H,V,G,a,b,path,an_swap w da,an_swap w db,area⟩
  exact ⟨u,h,v,g,U,H,V,G,a,b,path,an_swap w da,an_swap w db,
    bi_area_row w area (grp.cancel (an_swap w Jy) (an_swap w Fy) am_refl)⟩

#print axioms bq_column
#print axioms bq_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
