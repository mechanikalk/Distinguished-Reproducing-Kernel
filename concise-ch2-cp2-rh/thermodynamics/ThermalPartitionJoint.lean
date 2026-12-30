import ThermalPartitionSample
import ThermalPartitionCapacity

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

/-- The recovered ratio of the two partition totals, the raw energy
    change, the entropy comparison and the heat capacity all use one
    interval. The partition interval and its translated entropy
    interval have the same strictly positive width. -/
theorem thermal_partition_joint (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (six : ro_positive Q e o g)
    (first : ModeGeometry Q e o K L r s T x W p q A G N)
    (other : ModeGeometry Q e o K L r s S y z i j B H R)
    (pt : ro_positive Q e o T) (ps : ro_positive Q e o S)
    (pp : ro_positive Q e o p) (pq : ro_positive Q e o q)
    (hot : am_mul Q e o g Z₁ G) (cold : am_mul Q e o g Z₂ H)
    (lt : ro_less Q e o S T) :
    ∃ h d F C Z Y E I U V J l t X₁ X₂ b L₁ L₂ j' u' a' c' v' k',
      IntrinsicSum Q S h T ∧ ro_positive Q e o h ∧ IntrinsicSum Q B d A ∧ ro_positive Q e o d ∧
      am_mul Q e o F R N ∧ am_mul Q e o S C T ∧ am_mul Q e o C C Z ∧ am_mul Q e o Z F Y ∧
      am_mul Q e o Y H G ∧ am_mul Q e o Y Z₂ Z₁ ∧
      IntrinsicSum Q r A E ∧ IntrinsicSum Q r B I ∧
      am_mul Q e o T E U ∧ am_mul Q e o S I V ∧ IntrinsicSum Q V J U ∧ ro_positive Q e o J ∧
      RadialBand Q e o Y l t ∧ IntrinsicSum Q d l X₁ ∧ IntrinsicSum Q d t X₂ ∧
      EntropyBand Q e o d Y X₁ X₂ ∧ am_mul Q e o T X₁ J ∧ am_mul Q e o S X₂ J ∧
      am_mul Q e o T S b ∧ am_mul Q e o b l L₁ ∧ am_mul Q e o b t L₂ ∧
      am_mul Q e o h V L₁ ∧ am_mul Q e o h U L₂ ∧
      ro_positive Q e o j' ∧ IntrinsicSum Q l j' t ∧ IntrinsicSum Q X₁ j' X₂ ∧
      am_mul Q e o b j' u' ∧ am_mul Q e o h J u' ∧
      am_mul Q e o x y a' ∧ am_mul Q e o W z c' ∧ IntrinsicSum Q a' c' v' ∧
      ro_positive Q e o v' ∧ am_mul Q e o h v' J ∧ am_mul Q e o h h k' ∧ am_mul Q e o k' v' u' := by
  obtain ⟨h,d,_,_,_,_,_,_,_,_,_,F,_,_,_,_,_,_,
    sh,ph,bd,pd,ta,sb,vg,_,fy,fz,_,_,prod,fr,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,raw⟩ :=
    thermal_joint_endpoints w kc lp two three first other pt ps.1 pp pq lt
  obtain ⟨C,Z,Y,_,J,E,I,U,V,l,t,_,_,X₁,X₂,sc,_,cc,zf,hh,gk,pj,re,ri,te,si,vj,
    band,tl,st,dl,dt,entropy,tx,sy,_⟩ := raw ps
  have scale := thermal_partition_product w two three first other sc cc fy fz prod zf
  have ratio := thermal_partition_quotient w six hot cold scale
  obtain ⟨b,L₁,L₂,ts,bl,bt,hv,hu⟩ :=
    thermal_partition_secant w sh ph bd re ri te si vj tl st dl dt tx sy
  obtain ⟨j',u',pj',lj,xj,bj,hj⟩ :=
    thermal_partition_width w (ro_times w pt ps ts) ph pj vj dl dt bl bt hv hu
  obtain ⟨a',c',v',k',xy,wz,ac,pv,hc,sq,kv⟩ :=
    thermal_partition_capacity w kc lp two three first other pt ps pp pq sh ph ta sb vg hh gk hj
  exact ⟨h,d,F,C,Z,Y,E,I,U,V,J,l,t,X₁,X₂,b,L₁,L₂,j',u',a',c',v',k',sh,ph,bd,pd,fr,sc,cc,zf,
    scale,ratio,re,ri,te,si,vj,pj,band,dl,dt,entropy,tx,sy,ts,bl,bt,hv,hu,pj',lj,xj,bj,hj,
    xy,wz,ac,pv,hc,sq,kv⟩

#print axioms thermal_partition_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
