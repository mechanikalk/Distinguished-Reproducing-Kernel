import ThermalModeGeometry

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
variable {e o f r s p : X}

/-- Any positive first squared radius yields the two measured modes.
    The first quadrance determines the ratio and the second quadrance.
    The latter has positive spread, so its reciprocal gives the second
    form diagonal. Neither radius needs a count representation. -/
theorem thermal_scalar_modes (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (pp : ro_positive Q e o p) :
    ∃ T x W q A G N, ro_positive Q e o T ∧ ModeGeometry Q e o K L r s T x W p q A G N := by
  obtain ⟨x,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  obtain ⟨y,a,t,d,c,j,first,yp,read,at',_,xt,pa⟩ := thermal_excess_shell w kc lp pp ep
  have pt := inverse_positive w (compact_positive w first.1) xt
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨T,pT,rt,_⟩ := thermal_divide w pr pa
  obtain ⟨g,ra,_⟩ := am_total w (ad_axis w rt) a
  obtain ⟨b,pb,sb,_⟩ := thermal_divide w ps (ro_times w pr pa ra)
  obtain ⟨_,sa,_⟩ := am_total w (ad_axis w sb) a
  have ga := ad_right w (an_group w) three ra am_one_left sa
  have ba := (ro_dilate w ps sb sa).mpr ⟨a,pa,ga⟩
  obtain ⟨u,pu,bu⟩ := ro_trans w ba ⟨t,pt,at'⟩
  obtain ⟨W,pw,uw,_⟩ := thermal_divide w pu (ro_unit w)
  have wu := am_reverse w uw
  obtain ⟨q,wb,_⟩ := am_total w (ad_axis w wu) b
  have eq := an_swap w (ag_distrib w bu wb wu (am_one_right w (ad_axis w wu)))
  obtain ⟨z,b',u',D',C,J,second,zq,other,_,wb',_,_⟩ :=
    thermal_excess_shell w kc lp (ro_times w pw pb wb) eq
  have sb' := am_move w sb am_refl ((am_cancel w pw.2 wb wb').mpr am_refl) am_refl
  obtain ⟨A,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  obtain ⟨G,pg,_⟩ := am_total w (am_star_axis w (ro_self w pp.1)) q
  obtain ⟨N,xw,_⟩ := am_total w (ad_axis w xt) W
  exact ⟨T,x,W,q,A,G,N,pT,a,b',g,t,u',y,z,d,c,j,D',C,J,rt,ra,sb',first,yp,read,
    second,zq,other,pq,pg,xw⟩

#print axioms thermal_scalar_modes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
