import ThermalModeQuotient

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

/-- Apply the two measured quotient laws at exactly the same
    change of ratio. Their product is the quotient of the original
    products. Their endpoint sums have no cross correction. -/
theorem thermal_mode_cut (w : rw_marked Q e o f M D P)
    (ns : ¬ SameRow Q s o)
    (first : ModeGeometry Q e o K L r s T x W p q A G N)
    (next : ModeGeometry Q e o K L r s S y z i j B H R)
    (pp : ro_positive Q e o p) (pq : ro_positive Q e o q) (pd : ro_positive Q e o d)
    (tc : am_mul Q e o T c S) (td : am_mul Q e o T d h)
    (cd : IntrinsicSum Q c d e) :
    ∃ X₁ X₂ A₁ A₂ B₁ B₂ F a b l u,
      am_mul Q e o X₁ y x ∧ am_mul Q e o X₂ z W ∧
      RadialCell Q e o X₁ A₁ B₁ ∧ RadialCell Q e o X₂ A₂ B₂ ∧
      am_mul Q e o X₁ X₂ F ∧ am_mul Q e o F R N ∧
      IntrinsicSum Q A₁ A₂ a ∧ IntrinsicSum Q B₁ B₂ b ∧
      ro_positive Q e o a ∧ ro_positive Q e o b ∧ RadialBand Q e o F a b ∧
      am_mul Q e o S a l ∧ am_mul Q e o h B l ∧
      am_mul Q e o T b u ∧ am_mul Q e o h A u := by
  obtain ⟨ep,eq,add,_,prod,_,_,_,_,a,b,g,t,v,rt,ra,sb,at',xt,xa,bv,wv,wb⟩ :=
    thermal_geometry_read w first
  obtain ⟨ei,ej,ij,_,prod',_,_,_,_,a',b',g',t',v',rs,ra',sb',at'',yt,ya,bv',zv,zb⟩ :=
    thermal_geometry_read w next
  have ac := az_diff_axis w (am_star_axis w (ro_self w pd.1)) am_unit (an_swap w cd)
  obtain ⟨ca,cb⟩ := thermal_transport_quadrance w ns (aq_comm w tc ac) rt rs ra sb ra' sb'
  obtain ⟨f₁,a₁,b₁,l₁,u₁,fy,one,pa,pb,sa,hi,tb,hp⟩ :=
    thermal_mode_quotient w pp pd tc td cd ca at' at'' xt yt xa ya ep ei
  obtain ⟨f₂,a₂,b₂,l₂,u₂,fz,two,pa',pb',sa',hj,tb',hq⟩ :=
    thermal_mode_quotient w pq pd tc td cd cb bv bv' wv zv wb zb eq ej
  obtain ⟨F,fg,_⟩ := am_total w (ad_axis w fy) f₂
  obtain ⟨m,aa⟩ := (an_group w).reversible.toProbeSum.total a₁ a₂
  obtain ⟨n,bb⟩ := (an_group w).reversible.toProbeSum.total b₁ b₂
  obtain ⟨l,sm,_⟩ := am_total w (ad_axis w sa) m
  obtain ⟨u,tn,_⟩ := am_total w (ad_axis w tb) n
  obtain ⟨l',hB,_⟩ := am_total w (ad_axis w hi) B
  obtain ⟨u',hA,_⟩ := am_total w (ad_axis w hp) A
  have ll := (an_group w).single (ag_distrib w ij hi hj hB) (ag_distrib w aa sa sa' sm)
  have uu := (an_group w).single (ag_distrib w add hp hq hA) (ag_distrib w bb tb tb' tn)
  exact ⟨f₁,f₂,a₁,a₂,b₁,b₂,F,m,n,l,u,fy,fz,one,two,fg,aq_quad w fy fz fg prod' prod,
    aa,bb,ro_rise w pa.1 pa' aa,ro_rise w pb.1 pb' bb,
    thermal_band_join (thermal_band_point w one) (thermal_band_point w two) fg aa bb,
    sm,am_move w hB am_refl am_refl ll,tn,am_move w hA am_refl am_refl uu⟩

#print axioms thermal_mode_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
