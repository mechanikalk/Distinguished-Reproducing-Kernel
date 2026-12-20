import ThermalReturnBalance
import ThermalReturnGap
import ThermalCoupledProducts
import ThermalExcessTemperature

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

/-- The ordered temperature equation and the strictly positive
    excess already hold for each input of the compact table. The
    reciprocal pair of form products suffices, without a census
    or a representation of the squared radius as a count. -/
theorem thermal_return_local (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (half : am_mul Q e o r B e)
    (xx : ap_value Q e o x x a)
    (read : DiagonalEnergy Q e o K L r s x m p T S E) :
    RadialLe Q e o e m ∧ ro_less Q e o a m ∧ am_mul Q e o m p e ∧
    ro_positive Q e o T ∧ ro_positive Q e o S ∧
    (∃ b z, K x x b ∧ ap_value Q e o b b m ∧ Q b z ∧ L b z o ∧
      NearestContact Q e o (SameRow Q b) z p) ∧
    PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
    ∃ F G h n z l y t u P' C' h' j',
      (∃ i, IntrinsicSum Q m p i ∧ IntrinsicSum Q r i F) ∧
      IntrinsicSum Q e m h ∧ am_mul Q e o h h n ∧ am_mul Q e o m F n ∧
      am_mul Q e o s F z ∧ IntrinsicSum Q z c l ∧
      IntrinsicSum Q B y E ∧ ro_positive Q e o y ∧ am_mul Q e o l y g ∧
      (∃ q, am_mul Q e o r E q ∧ IntrinsicSum Q q G c) ∧
      IntrinsicSum Q T T t ∧ IntrinsicSum Q S S u ∧ IntrinsicSum Q t u e ∧
      ro_positive Q e o u ∧ RadialLe Q e o u t ∧ ro_less Q e o t e ∧
      am_mul Q e o t u P' ∧ am_mul Q e o F P' e ∧ am_mul Q e o c P' C' ∧
      IntrinsicSum Q s C' h' ∧ am_mul Q e o g P' j' ∧ am_mul Q e o h' y j' ∧
      ∀ y', am_mul Q e o h' y' j' ↔ SameRow Q y' y := by
  obtain ⟨em,am',mp,pt,ps,contact,F,G,i,j,A,N,U,V,q,pair,re,qg⟩ :=
    thermal_return_balance w ee kc lp two three four xx read
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,out,_⟩,⟨_,_,_,_,_,_,_,cold,_⟩,_⟩ := read
  obtain ⟨fits,top,_⟩ := thermal_mode_maximum w two three out pt am_refl
  obtain ⟨fit,near,_⟩ := thermal_mode_maximum w two three cold ps am_refl
  obtain ⟨u',t',_,_,_,_,_,_,tt,ss,_,um,_,_,_,_,_,_,_,_,_,pu,_⟩ :=
    thermal_spread_balance w two three four mp pair
  have le := thermal_le_scale w pu.1 em (am_one_right w (ad_axis w um)) um
  obtain ⟨⟨_,_,tt',ss',tu'⟩,_⟩ := thermal_coupled_complement w two mp pair
  obtain ⟨ma,_,ra,_,pf,_,_,_,⟨h,n,eh,hh,mf⟩,_,⟨z,l,_,sf,zc,lg,df⟩,_⟩ :=
    thermal_coupled_products w two three four nine mp tt' ss' tu' pair
  obtain ⟨y,by',py,ly⟩ := thermal_return_gap w two three four six nine half re qg pf sf zc lg df
  obtain ⟨t,u,P',C',h',j',rt,rs,tu,prod,fp,cp,sh,gp,hy,only⟩ :=
    thermal_excess_temperature w two three four six mp pair sf zc ly
  have su := (an_group w).single ss rs
  have tv := (an_group w).single tt rt
  have pos := ro_pos_transfer w pu su
  have order := thermal_le_trans w (thermal_le_same w (am_rev su))
    (thermal_le_trans w le (thermal_le_same w tv))
  exact ⟨em,am',mp,pt,ps,contact,⟨fits,top⟩,⟨fit,near⟩,
    F,G,h,n,z,l,y,t,u,P',C',h',j',⟨i,ma,ra⟩,eh,hh,mf,sf,zc,by',py,ly,⟨q,re,qg⟩,
    rt,rs,tu,pos,order,⟨u,pos,tu⟩,prod,fp,cp,sh,gp,hy,only⟩

#print axioms thermal_return_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
