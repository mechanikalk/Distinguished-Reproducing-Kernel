import RHPolarDrift
import RHSignedMinor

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Uniform control of the reciprocal near the unit from below.
    For a positive tolerance y use the radius gap y/(1+y). -/
theorem polar_reciprocal_bound (w : rw_marked Q e o f M D P)
    (py : ro_positive Q e o y) :
    ∃ b, ro_positive Q e o b ∧ ∀ r d g, ro_positive Q e o r →
      IntrinsicSum Q r d e → am_mul Q e o g r d →
      ro_less Q e o d b → ro_less Q e o g y := by
  have ry := am_star_axis w (ro_self w py.1)
  obtain ⟨i,ri,ey,_⟩ := ah_sum w am_unit ry
  have pi := ro_rise w (ro_unit w).1 py ey
  obtain ⟨b,bi⟩ := ap_divide w ri ry pi.2
  have pb : ro_positive Q e o b :=
    ⟨ro_quot w pi.1 py.1 pi.2 bi,fun z => py.2 ((am_zero w bi).mpr (.inl z))⟩
  refine ⟨b,pb,?_⟩
  intro r d g pr rd gr db
  obtain ⟨l,id',_⟩ := am_total w ri d
  obtain ⟨j,yd,_⟩ := am_total w ry d
  obtain ⟨p,yr,_⟩ := am_total w ry r
  have dj := ad_right w (an_group w) ey am_one_left yd id'
  have pj := ag_distrib w rd yr yd (am_one_right w ry)
  obtain ⟨v,pv,lv⟩ := (ro_dilate w pi id' (aq_comm w bi ri)).mp db
  have rr := am_star_axis w (ro_self w pr.1)
  apply (ro_dilate w pr (aq_comm w gr rr) (aq_comm w yr rr)).mpr
  obtain ⟨u,du⟩ := (an_group w).reversible.toProbeSum.total d v
  have up := (an_group w).cancel (az_rotate w (an_swap w dj) du lv) (an_swap w pj) am_refl
  exact ⟨v,pv,(ag_rows w am_refl am_refl up).mp du⟩

/-- The excess of H above two is g + g delta/2, where
    delta = 1 - rho and g rho = delta. It is strictly between zero and 2g. -/
theorem polar_excess (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e i) (pr : ro_positive Q e o r) (pd : ro_positive Q e o d)
    (rd : IntrinsicSum Q r d e) (ar : am_mul Q e o a r e)
    (aa : IntrinsicSum Q a a p) (pa : IntrinsicSum Q p a q)
    (qr : IntrinsicSum Q q r k) (hh : IntrinsicSum Q h h k) :
    ∃ g l z u, am_mul Q e o g r d ∧ IntrinsicSum Q e g a ∧
      am_mul Q e o g d l ∧ IntrinsicSum Q z z l ∧ IntrinsicSum Q g z u ∧
      IntrinsicSum Q i u h ∧ ro_positive Q e o u ∧
      ∀ y t, ro_less Q e o g y → IntrinsicSum Q y y t → ro_less Q e o u t := by
  have group := an_group w
  obtain ⟨g,rg,ge,_⟩ := ah_subtract w (ad_axis w ar) am_unit
  have eg := an_swap w ge
  obtain ⟨d',gd',_⟩ := am_total w rg r
  have eq := group.cancel (ad_right w group eg am_one_left gd' ar) rd am_refl
  have gd := am_move w gd' am_refl am_refl eq
  have pg : ro_positive Q e o g :=
    ⟨ro_quot w pr.1 pd.1 pr.2 gd, fun h => pd.2 ((am_zero w gd).mpr (.inl h))⟩
  obtain ⟨l,gl,_⟩ := am_total w rg d
  have dl := ag_distrib w rd gd gl (am_one_right w rg)
  obtain ⟨z,pz,zz,_⟩ := shell_tolerance w (ro_times w pg pd gl)
  obtain ⟨u,gz⟩ := group.reversible.toProbeSum.total g z
  have pu := ro_rise w pg.1 pz gz
  obtain ⟨j,gg⟩ := group.reversible.toProbeSum.total g g
  obtain ⟨m,il⟩ := group.reversible.toProbeSum.total i l
  obtain ⟨v,jl⟩ := group.reversible.toProbeSum.total j l
  obtain ⟨n,ii⟩ := group.reversible.toProbeSum.total i i
  have rel : IntrinsicSum Q r a m := by
    obtain ⟨b,el⟩ := group.reversible.toProbeSum.total e l
    have rb := az_rotate w rd dl el
    exact az_rotate w rb ge (an_swap w (az_rotate w two el il))
  have ij := raq_medial w eg eg two gg aa
  have pm := az_rotate w pa (an_swap w rel) qr
  have nv := raq_medial w ij il ii jl pm
  have uu := raq_medial w gg zz gz gz jl
  obtain ⟨j',iu⟩ := group.reversible.toProbeSum.total i u
  have sh := ri_half_unique w (raq_medial w ii uu iu iu nv) hh am_refl
  refine ⟨g,l,z,u,gd,eg,gl,zz,gz,(ag_rows w am_refl am_refl sh).mp iu,pu,?_⟩
  intro y t gy yy
  obtain ⟨b,zb⟩ := group.reversible.toProbeSum.total z d
  have zg := az_rotate w zz zb (an_swap w dl)
  have zy := ro_trans w (show ro_less Q e o z g from ⟨b,ro_rise w pz.1 pd zb,zg⟩) gy
  obtain ⟨m,pm,gm⟩ := gy
  obtain ⟨n,pn,zn⟩ := zy
  obtain ⟨v,mn⟩ := group.reversible.toProbeSum.total m n
  exact ⟨v,ro_rise w pm.1 pn mn,raq_medial w gm zn gz mn yy⟩

#print axioms polar_reciprocal_bound
#print axioms polar_excess
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
