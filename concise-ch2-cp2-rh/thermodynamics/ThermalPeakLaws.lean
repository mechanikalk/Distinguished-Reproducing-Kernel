import ThermalPeakModes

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

/-- Moving to a larger count radius strictly raises the greatest
    fitting ratio, separates the entropy readings, and fixes the two
    positive energy changes on the same pair of measurements. -/
theorem thermal_peak_laws (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (cn : rc_count Q e o n) (cm : rc_count Q e o m)
    (nz : ¬ SameRow Q n o) (nm : ro_less Q e o n m) :
    ∃ S T y z i j B H R x W p q A G N,
      PeakRatio Q e o K L r s n S ∧ PeakRatio Q e o K L r s m T ∧
      ro_positive Q e o S ∧ ro_less Q e o S T ∧
      ModeGeometry Q e o K L r s S y z i j B H R ∧ SameRow Q i n ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧ SameRow Q p m ∧
      (∀ t v x y, EntropyBand Q e o A N t v → EntropyBand Q e o B R x y →
        ro_less Q e o x v) ∧
      (∃ i j p q, EntropyBand Q e o B R i j ∧ EntropyBand Q e o A N p q ∧
        ro_less Q e o j p) ∧
      ∃ h d U V g F a b l u J Z E I C D' Y X₁ X₂,
        IntrinsicSum Q S h T ∧ IntrinsicSum Q B d A ∧
        am_mul Q e o T A U ∧ am_mul Q e o S B V ∧ IntrinsicSum Q V g U ∧ ro_positive Q e o g ∧
        am_mul Q e o F R N ∧ RadialBand Q e o F a b ∧ am_mul Q e o S a l ∧ am_mul Q e o T b u ∧
        (∀ z c, EndpointTrial Q e o T S l u z c g ↔ SameRow Q z d ∧ SameRow Q c e) ∧
        IntrinsicSum Q h h Z ∧ IntrinsicSum Q g Z J ∧ ro_positive Q e o J ∧
        IntrinsicSum Q r A E ∧ IntrinsicSum Q r B I ∧ am_mul Q e o T E C ∧
        am_mul Q e o S I D' ∧ IntrinsicSum Q D' J C ∧
        EntropyBand Q e o d Y X₁ X₂ ∧ am_mul Q e o T X₁ J ∧ am_mul Q e o S X₂ J := by
  have mz : ¬ SameRow Q m o := (ro_pos_iff w).mpr
    (ro_trans w ((ro_pos_iff w).mp ⟨roc_nonnegative w cn,nz⟩) nm) |>.2
  obtain ⟨_,c,T,x,W,p,q,A,G,N,_,_,_,_,cc,ct,pt,first,pp,pq,pm,_,_,_,_,_,_,hot,_,prec⟩ :=
    thermal_peak_modes w k' l' two three five cm mz
  obtain ⟨_,b',S,y,z,i,j,B,H,R,_,_,_,_,cb,bs,ps,next,_,_,in',_,_,_,_,_,_,cold,_⟩ :=
    thermal_peak_modes w k' l' two three five cn nz
  have lt := (thermal_mode_radius_order w two next first).1.mp
    (ro_lt_rows w nm (am_rev in') (am_rev pm))
  obtain ⟨h,d,U,V,g,_,_,_,_,_,_,F,a,b,l,u,_,_,sh,_,bd,_,ta,sb,vg,pg,_,_,_,_,_,fr,
    _,_,_,_,band,sa,_,tb,_,_,_,_,_,_,fixed,raw,_,_,_,_,_,_,_,_,order,all⟩ :=
    thermal_finite_laws w k' l' two three first next pt ps.1 pp pq lt
  obtain ⟨_,_,Y,Z,J,E,I,C,D',_,_,_,_,X₁,X₂,_,_,_,_,hh,gk,pj,re,ri,te,si,jc,
    _,_,_,_,_,direct,tx,sy,_⟩ := raw ps
  exact ⟨S,T,y,z,i,j,B,H,R,x,W,p,q,A,G,N,cold,hot,ps,lt,next,in',first,pm,order,
    (all prec).2 c m b' n cc cm cb cn mz nz ct bs,
    h,d,U,V,g,F,a,b,l,u,J,Z,E,I,C,D',Y,X₁,X₂,sh,bd,ta,sb,vg,pg,fr,band,sa,tb,
    fixed,hh,gk,pj,re,ri,te,si,jc,direct,tx,sy⟩

#print axioms thermal_peak_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
