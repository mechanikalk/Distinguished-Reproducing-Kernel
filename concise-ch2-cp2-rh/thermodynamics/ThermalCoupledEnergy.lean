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

/-- Each individual raw energy times four gives twice the
    displacement plus the second squared radius. -/
theorem thermal_mode_raw_identity (w : rw_marked Q e o f M D P)
    (three : IntrinsicSum Q r e s)
    (rr : am_mul Q e o r r c)
    (geo : ModeGeometry Q e o K L r s T x W p q A G N)
    (xw : IntrinsicSum Q x W E) (te : am_mul Q e o T E U)
    (cu : am_mul Q e o c U Z) (rA : am_mul Q e o r A Y) :
    IntrinsicSum Q Y q Z := by
  obtain ⟨_,_,pq,_,_,_,_,_,_,_,_,_,_,_,rt,ra,sb,_,_,xa,_,_,wb⟩ := thermal_geometry_read w geo
  have ge := am_compose w (am_compose w rr rt ra) te cu
  obtain ⟨P',rp,_⟩ := am_total w (ad_axis w rr) p
  obtain ⟨R,rq,_⟩ := am_total w (ad_axis w rr) q
  obtain ⟨C,sq,_⟩ := am_total w (ad_axis w sb) q
  have gx := aq_comm w (raq_cross w ra xa rp) (ad_axis w ge)
  have gw := aq_comm w (raq_cross w sb wb sq) (ad_axis w ge)
  exact thermal_regroup w (ag_distrib w pq rp rq rA)
    (ad_right w (an_group w) three rq am_one_left sq) (ag_distrib w xw gx gw ge)

/-- At complementary ratios the combined raw energy exceeds the
    normalized reading by exactly the unit. Both raw readings were
    computed on their own forms before this comparison. -/
theorem thermal_coupled_energy (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (rr : am_mul Q e o r r c)
    (tt : IntrinsicSum Q T T t) (ss : IntrinsicSum Q S S u) (tu : IntrinsicSum Q t u e)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V) :
    IntrinsicSum Q e U V ∧
      ∃ h k, am_mul Q e o r A h ∧ IntrinsicSum Q h b k ∧ am_mul Q e o c V k := by
  obtain ⟨x,W,i,j,B,H,R,y,z,k,l,C,I,J,E,Y,U₁,U₂,L₁,L₂,
    outer,_,inner,_,_,_,_,jl,bc,_,xw,yz,tb,sc,us,te,sy,ls⟩ := pair
  obtain ⟨ei,ej,ij,_⟩ := thermal_geometry_read w outer
  obtain ⟨ek,el,kl,_⟩ := thermal_geometry_read w inner
  have re := raq_medial w ei ej two ij xw
  have ry := raq_medial w ek el two kl yz
  have ti := ag_distrib w re (aq_comm w (thermal_twice w two tt) (ad_axis w tb)) tb te
  have sj := ag_distrib w ry (aq_comm w (thermal_twice w two ss) (ad_axis w sc)) sc sy
  have rr' := ad_axis w rr
  have rc := am_closed w rr rr'
  obtain ⟨h,ra,_⟩ := am_total w rr' A
  obtain ⟨g,cv,_⟩ := am_total w rc V
  obtain ⟨v,rb,_⟩ := am_total w rr' B
  obtain ⟨w',rc',_⟩ := am_total w rr' C
  obtain ⟨l₁,cl,_⟩ := am_total w rc L₁
  obtain ⟨l₂,cl',_⟩ := am_total w rc L₂
  have one := thermal_mode_raw_identity w three rr outer xw te cl rb
  have next := thermal_mode_raw_identity w three rr inner yz sy cl' rc'
  exact ⟨raq_medial w ti sj tu us ls,h,g,ra,
    raq_medial w one next (ag_distrib w bc rb rc' ra) jl (ag_distrib w ls cl cl' cv),cv⟩

#print axioms thermal_mode_raw_identity
#print axioms thermal_coupled_energy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
