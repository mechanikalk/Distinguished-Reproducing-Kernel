import ThermalCoupledModes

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

/-- Use precisely the two measured shells as factors. The upper
    endpoint is the displacement, and the lower endpoint adds
    the two quadrances. -/
theorem thermal_mode_band (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (tt : IntrinsicSum Q T T t)
    (geo : ModeGeometry Q e o K L r s T x W i j B H R) :
    ∃ b g h, am_mul Q e o r t g ∧ am_mul Q e o s b g ∧
      IntrinsicSum Q t b h ∧ RadialBand Q e o R h B := by
  obtain ⟨a,b,g,u,v,y,z,_,_,_,_,_,_,rt,ra,sb,first,yi,read,next,zj,read',ij,_,xw⟩ := geo
  have at' := am_congr w rt (thermal_twice w two tt) am_refl am_refl
  obtain ⟨h,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨b,g,h,am_move w ra am_refl at' am_refl,sb,(ag_rows w at' am_refl am_refl).mp ab,
    thermal_band_join (thermal_band_point w ⟨y,u,first.1,yi,read⟩)
      (thermal_band_point w ⟨z,v,next.1,zj,read'⟩) xw ab ij⟩

/-- The four measured factors give the interval [A+5/3,2A].
    The lower shift comes from both second quadrances together. -/
theorem thermal_coupled_band (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k)
    (tt : IntrinsicSum Q T T t) (ss : IntrinsicSum Q S S u) (tu : IntrinsicSum Q t u e)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V) :
    ∃ h l v, am_mul Q e o s h k ∧ ro_positive Q e o h ∧
      IntrinsicSum Q A h l ∧ IntrinsicSum Q A A v ∧ EntropyBand Q e o A N l v := by
  obtain ⟨x,W,i,j,B,H,R,y,z,k',l,C,I,J,_,_,_,_,_,_,first,_,next,_,_,_,_,_,bc,rj,_⟩ := pair
  obtain ⟨q,g,f',rt,sq,tq,one⟩ := thermal_mode_band w two tt first
  obtain ⟨p,d,f'',ru,sp,up,other⟩ := thermal_mode_band w two ss next
  obtain ⟨n,qp⟩ := (an_group w).reversible.toProbeSum.total q p
  obtain ⟨h,sum⟩ := (an_group w).reversible.toProbeSum.total f' f''
  have en := raq_medial w tq up tu qp sum
  have rs := ad_axis w sq
  obtain ⟨m,sm,_⟩ := am_total w rs n
  have mr := (an_group w).single (ag_distrib w qp sq sp sm)
    (ag_distrib w tu rt ru (am_one_right w (ad_axis w rt)))
  obtain ⟨c,sh,_⟩ := am_total w rs h
  have ck := (an_group w).single (ag_distrib w en (am_one_right w rs)
    (am_move w sm am_refl am_refl mr) sh) (an_swap w five)
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have pk := ro_rise w pr.1 ps five
  have positive := (ro_pos_iff w).mpr ((ro_dilate w ps (am_zero_right w rs)
    (am_move w sh am_refl am_refl ck)).mpr ((ro_pos_iff w).mp pk))
  obtain ⟨lo,ah⟩ := (an_group w).reversible.toProbeSum.total A h
  obtain ⟨hi,aa⟩ := (an_group w).reversible.toProbeSum.total A A
  exact ⟨h,lo,hi,am_move w sh am_refl am_refl ck,positive,ah,aa,
    h,A,thermal_band_join one other rj sum bc,ah,aa⟩

#print axioms thermal_mode_band
#print axioms thermal_coupled_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
