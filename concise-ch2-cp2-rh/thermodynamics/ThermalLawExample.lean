import ThermalLawSample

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

/-- The count pairs (3,1) and (4,1) exhibit both energy
    comparisons, strict separation and the absolute calibration
    at the origin. All three geometries use the same tables. -/
theorem thermal_law_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k) :
    ∃ c T S x W p q A G N y z i j B H R, IntrinsicSum Q s e c ∧
      am_mul Q e o s T e ∧ am_mul Q e o c S e ∧ ro_positive Q e o S ∧ ro_less Q e o S T ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧ ModeGeometry Q e o K L r s S y z i j B H R ∧
      (∃ a b l u g, RadialBand Q e o N a b ∧ am_mul Q e o o a l ∧ SameRow Q l o ∧
        am_mul Q e o T b u ∧ am_mul Q e o T A g ∧ ro_positive Q e o g ∧
        ∀ z c, EndpointTrial Q e o T o l u z c g ↔ SameRow Q z A ∧ SameRow Q c e) ∧
      (∃ a b l u, EntropyBand Q e o B R a b ∧ EntropyBand Q e o A N l u ∧ ro_less Q e o b l) ∧
      ∃ h d U V g F a b l u J Z Y X₁ X₂,
        IntrinsicSum Q S h T ∧ IntrinsicSum Q B d A ∧ am_mul Q e o T A U ∧
        am_mul Q e o S B V ∧ IntrinsicSum Q V g U ∧ ro_positive Q e o g ∧
        am_mul Q e o F R N ∧ RadialBand Q e o F a b ∧ am_mul Q e o S a l ∧ am_mul Q e o T b u ∧
        (∀ z c, EndpointTrial Q e o T S l u z c g ↔ SameRow Q z d ∧ SameRow Q c e) ∧
        IntrinsicSum Q h h Z ∧ IntrinsicSum Q g Z J ∧ ro_positive Q e o J ∧
        EntropyBand Q e o d Y X₁ X₂ ∧ am_mul Q e o T X₁ J ∧ am_mul Q e o S X₂ J := by
  have ce := count_one w
  have cs := rc_succ (rc_succ ce two) three
  obtain ⟨c,four⟩ := (an_group w).reversible.toProbeSum.total s e
  have cc := rc_succ cs four
  have low := roc_next w three
  have ne := (ro_unit w).2
  obtain ⟨T,x,W,p,q,A,G,N,st,pt,first,pp,pq,prec⟩ :=
    thermal_law_sample w k' l' two three five cs ce ne two low
  obtain ⟨S,y,z,i,j,B,H,R,cS,ps,next,_⟩ :=
    thermal_law_sample w k' l' two three five cc ce ne two (ro_trans w low (roc_next w four))
  obtain ⟨v,sv,_⟩ := am_total w (ad_axis w st) S
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pos := ro_rise w pr.1 (ro_unit w) three
  have lt := (ro_dilate w pos sv st).mpr ⟨S,ps,ad_right w (an_group w) four sv am_one_left cS⟩
  obtain ⟨h,d,U,V,g,_,_,_,_,_,_,F,a,b,l,u,_,_,sh,_,bd,_,ta,sb,vg,pg,_,_,_,_,_,fr,
    _,_,_,_,band,sa,_,tb,_,_,_,_,_,_,fixed,raw,_,_,_,_,_,_,_,_,_,all⟩ :=
    thermal_finite_laws w k' l' two three first next pt ps.1 pp pq lt
  obtain ⟨_,_,Y,Z,J,_,_,_,_,_,_,_,_,X₁,X₂,_,_,_,_,hh,gk,pj,_,_,_,_,_,_,_,_,_,_,direct,tx,sy,_⟩ :=
    raw ps
  exact ⟨c,T,S,x,W,p,q,A,G,N,y,z,i,j,B,H,R,four,st,cS,ps,lt,first,next,
    thermal_origin_calibration w k' l' two three first pt pp pq,
    (all prec).2 s e c e cs ce cc ce ne ne st cS,
    h,d,U,V,g,F,a,b,l,u,J,Z,Y,X₁,X₂,sh,bd,ta,sb,vg,pg,fr,band,sa,tb,fixed,hh,gk,pj,direct,tx,sy⟩

#print axioms thermal_law_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
