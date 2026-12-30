import RHProjectorReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n d x y u r g : X}

/-- Orthogonal lifts (1,x) and (1,y) would give equal norms to their
    sum and difference, hence |x-y|² = 4 + |x+y|². -/
theorem short_mirror (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e n) (nn : IntrinsicSum Q n n d)
    (yu : IntrinsicSum Q y u x) (uu : ap_value Q e o u u r)
    (rg : IntrinsicSum Q r g d) (pg : ro_positive Q e o g) :
    ¬ hs_pair Q e o true e x e y o := by
  intro xy
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have yx := hs_swap w xy am_star_zero
  obtain ⟨a,aa⟩ := hs_total w true am_unit am_unit x x
  obtain ⟨b,bb⟩ := hs_total w true am_unit am_unit y y
  have sa := hs_adjoint w aa aa
  have sb := hs_adjoint w bb bb
  obtain ⟨h,ab⟩ := add a b
  obtain ⟨v,xv⟩ := add x y
  have av := hs_swap w (hs_add w aa yx ee xv (zero a).2) sa
  have bv := hs_swap w (hs_add w xy bb ee xv (zero b).1) sb
  have vv := hs_add w av bv ee xv ab
  obtain ⟨c,bc,_⟩ := group.inverse b
  have sc := ro_difference w sb am_star_zero bc
  have au := hs_swap w (hs_minus_left w aa yx (zero e).2 yu (zero a).1) sa
  have bu := hs_swap w (hs_minus_left w xy bb (zero e).2 yu bc) sc
  have diff := hs_minus_left w au bu (zero e).2 yu (an_swap w (ro_back w ab bc))
  have raw : hs_pair Q e o true o u o u r :=
    ⟨o,o,r,r,am_star_zero,am_zero_left,uu,am_refl,(zero r).1⟩
  have rn := an_sum_axis w am_unit am_unit ee
  have sn := ap_star_add w am_star_one am_star_one ee ee
  obtain ⟨_,nl,_⟩ := am_total w rn n
  have ne := am_one_right w rn
  have nd := am_move w nl am_refl am_refl (group.single (ag_distrib w ee ne ne nl) nn)
  obtain ⟨s,sv,_⟩ := ap_total w v v
  obtain ⟨t,ds⟩ := add d s
  have sum : hs_pair Q e o true n v n v t := ⟨n,d,s,s,sn,nd,sv,am_refl,ds⟩
  have tr := am_trans (hs_unique w sum vv) (hs_unique w diff raw)
  have dr := (ag_rows w am_refl am_refl tr).mp ds
  obtain ⟨p,sg⟩ := add s g
  exact (ro_rise w (ro_diag w sv) pg sg).2 (group.cancel (az_rotate w dr sg rg) (zero d).2 am_refl)

#print axioms short_mirror
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
