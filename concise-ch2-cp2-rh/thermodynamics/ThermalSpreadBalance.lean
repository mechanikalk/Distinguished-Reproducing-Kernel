import ThermalSpreadForms
import ThermalCoupledComplement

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

/-- Each raw energy is read with the spread of its own first
    shell. Twice their weighted sum plus the product of the two
    second forms gives four. Only reciprocity of the first squared
    radii is needed in addition to the two mode measurements. -/
theorem thermal_spread_balance (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (mp : am_mul Q e o m p e)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V) :
    ∃ u v D C i j E h, IntrinsicSum Q T T v ∧ IntrinsicSum Q S S u ∧
      IntrinsicSum Q u v e ∧ am_mul Q e o u m v ∧ am_mul Q e o v p u ∧
      IntrinsicSum Q D C V ∧
      (∃ y b c d F H R I, ModeGeometry Q e o K L r s T y b c d F H R ∧
        SameRow Q c m ∧ IntrinsicSum Q y b I ∧ am_mul Q e o T I D) ∧
      (∃ y b c d F H R I, ModeGeometry Q e o K L r s S y b c d F H R ∧
        SameRow Q c p ∧ IntrinsicSum Q y b I ∧ am_mul Q e o S I C) ∧
      am_mul Q e o u D i ∧ am_mul Q e o v C j ∧ IntrinsicSum Q i j E ∧
      IntrinsicSum Q E E h ∧ IntrinsicSum Q h G c ∧
      ro_positive Q e o u ∧ ro_positive Q e o v := by
  obtain ⟨⟨_,_,tt,ss,tu⟩,_⟩ := thermal_coupled_complement w two mp pair
  obtain ⟨x,W,i,j,B,H,R,y,z,k,l,C,I,J,X₁,X₂,_,_,D₁,D₂,
    outer,im,inner,kp,xy,wz,_,_,_,_,xw,yz,_,_,_,te,sy,sum⟩ := pair
  obtain ⟨_,_,_,_,_,px,_,_,_,v,_,_,_,_,rt,rv,sq,at',xt,xv,qv,wv,_⟩ := thermal_geometry_read w outer
  obtain ⟨_,_,_,_,_,py,_,_,_,u,_,_,_,_,rs,ru,sp,bu,yu,yb,pv,zv,_⟩ := thermal_geometry_read w inner
  have eq := am_congr w rt (thermal_twice w two tt) am_refl am_refl
  have eq' := am_congr w rs (thermal_twice w two ss) am_refl am_refl
  have vu := (ag_rows w eq eq' am_refl).mpr tu
  have xu := am_move w xt am_refl ((an_group w).cancel at' vu am_refl) am_refl
  have yv := am_move w yu am_refl ((an_group w).cancel bu (an_swap w vu) am_refl) am_refl
  have um := am_move w (thermal_reassociate w (am_reverse w xu) xv am_one_left) am_refl im am_refl
  have vp := am_move w (thermal_reassociate w (am_reverse w yv) yb am_one_left) am_refl kp am_refl
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨_,nine,_⟩ := am_total w (ad_axis w sq) s
  obtain ⟨add,⟨m',_,total,sm,cg⟩,_,_,_,_,_,fu,gv,cu,sh,dv⟩ :=
    thermal_pair_channels w two three four nine vu rv ru sq sp xu yv qv pv wv zv xy wz
  obtain ⟨_,uv',_⟩ := am_total w (ad_axis w um) v
  have prod := aq_quad w xu yv xy uv' (am_one_left (x:=e))
  have uv := am_move w uv' am_refl am_refl ((am_cancel w (ro_times w px py xy).2 prod fu).mpr am_refl)
  obtain ⟨_,ul,_⟩ := am_total w (ad_axis w (am_reverse w fu)) m'
  have zg := thermal_spread_forms w ps nine sm cg gv cu sh dv ul
  obtain ⟨i',ud,_⟩ := am_total w (ad_axis w um) D₁
  obtain ⟨j',vc,_⟩ := am_total w (ad_axis w vp) D₂
  obtain ⟨E,ij⟩ := (an_group w).reversible.toProbeSum.total i' j'
  obtain ⟨h,ee,hg⟩ := thermal_spread_sum w two three four add total xw yz fu ul zg rt rs te sy ud vc uv ij
  exact ⟨u,v,D₁,D₂,i',j',E,h,(ri_double w two).mp rt,(ri_double w two).mp rs,an_swap w vu,um,vp,sum,
    ⟨x,W,i,j,B,H,R,X₁,outer,im,xw,te⟩,⟨y,z,k,l,C,I,J,X₂,inner,kp,yz,sy⟩,ud,vc,ij,ee,hg,
    inverse_positive w px xu,inverse_positive w py yv⟩

#print axioms thermal_spread_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
