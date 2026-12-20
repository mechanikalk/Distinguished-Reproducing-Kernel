import ThermalExcessReading
import ThermalExcessIdentity
import ThermalExcessRange
import ThermalMassAt
import ThermalColdReading

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The same peak, contact and fitted temperatures supply the
    weighted energy, the product of emitted totals and the inverse
    scale. Each product factor is a measured reading, and the
    supremum uses a common diagonal output for both readings. -/
theorem thermal_excess_core (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (gg : am_mul Q e o g g H) (half : am_mul Q e o r B e)
    (ni : ¬ SameRow Q i o) (energy : WeightedEnergy Q e o K L r s k i T S E) :
    ∃ m p F G a b A N U V z l j x y h n X₁ B₁ Z₁ X₂ B₂ Z₂ Z,
      rc_count Q e o m ∧ ¬ SameRow Q m o ∧ RadialLe Q e o i m ∧ am_mul Q e o m p e ∧
      CoupledModes Q e o K L r s m p T S F G a b A N U V ∧
      (∃ A' N', ContactModes Q e o K L r s i S p A' N') ∧
      am_mul Q e o s F z ∧ IntrinsicSum Q z c l ∧
      ro_less Q e o m l ∧ rc_count Q e o j ∧ ro_less Q e o l j ∧
      IntrinsicSum Q B x E ∧ ro_positive Q e o x ∧ am_mul Q e o l x g ∧
      am_mul Q e o r x y ∧ (∃ t, am_mul Q e o H Z t ∧ am_mul Q e o s t y) ∧
      IntrinsicSum Q m e h ∧ IntrinsicSum Q h h n ∧ am_mul Q e o n T m ∧ am_mul Q e o n S e ∧
      ModeReading Q e o K L n m X₁ B₁ Z₁ ∧ ModeReading Q e o K L n e X₂ B₂ Z₂ ∧
      am_mul Q e o Z₁ Z₂ Z ∧ ro_positive Q e o Z ∧
      (∃ v, EmittedProduct Q e o K L n m e
        (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v ∧
        ro_positive Q e o v ∧ ro_less Q e o v Z) ∧
      ∀ t, (∀ v, EmittedProduct Q e o K L n m e
        (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v → RadialLe Q e o v t) ↔
        RadialLe Q e o Z t := by
  obtain ⟨m,p,D,C,V,G,u,v,report,ss,tt,mix⟩ := energy
  obtain ⟨_,re,hg⟩ := thermal_excess_balance w ee kc lp two three five four report ss tt mix
  obtain ⟨W',_,z',A,N,U,_,_,F,a,b,obs,pair,
    ⟨_,_,_,_,_,_,_,_,out,im,_⟩,y',w',i',j',A',G',N',_,inside,kp,_⟩ := report
  obtain ⟨cm,nm,_,_,_,mp,pt,ps,_⟩ := thermal_observation_read w ee kc lp two three five obs
  have le := (thermal_retained_count w kc lp ni obs.1 obs.2.1).2.2
  obtain ⟨hot,top,_⟩ := thermal_mode_maximum w two three out pt im
  obtain ⟨cold,near,_⟩ := thermal_mode_maximum w two three inside ps kp
  have contact : ContactModes Q e o K L r s i S p A' N' :=
    ⟨W',z',y',w',i',j',G',obs.1,obs.2.2.1,⟨cold,near⟩,inside⟩
  obtain ⟨h,n,X₁,B₁,Z₁,X₂,B₂,Z₂,Z,mh,hh,_,tm,se,first,last,prod,pz,_,sample,sup,
    exch,z,l,_,_,_,sf,zc,dz,li,_⟩ :=
    thermal_mass_at w kc lp two three five six four nine gg cm nm mp ⟨hot,top⟩ ⟨cold,near⟩ pair
  obtain ⟨x,y,bx,px,rx,hz,lx⟩ :=
    thermal_excess_identity w two three four six nine gg half re hg pz exch sf zc dz li
  obtain ⟨⟨_,_,tt',ss',tu⟩,_⟩ := thermal_coupled_complement w two mp pair
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,em,sq,mf⟩,_⟩ :=
    thermal_coupled_products w two three four nine mp tt' ss' tu pair
  obtain ⟨ml,j,cj,lj⟩ := thermal_excess_range w two three four cm nm em sq mf sf zc
  exact ⟨m,p,F,G,a,b,A,N,U,V,z,l,j,x,y,h,n,X₁,B₁,Z₁,X₂,B₂,Z₂,Z,cm,nm,le,mp,pair,
    ⟨A',N',contact⟩,sf,zc,ml,cj,lj,bx,px,lx,rx,hz,mh,hh,tm,se,first,last,prod,pz,sample,sup⟩

#print axioms thermal_excess_core
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
