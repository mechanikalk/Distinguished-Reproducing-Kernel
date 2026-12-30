import ThermalReturnReading
import ThermalSpreadBalance
import ThermalSpreadFixed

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

/-- Conservation at an arbitrary diagonal follows by the two
    independent readings of its radii. This calculation is local.
    There is no iteration or condition on which rows are kept. -/
theorem thermal_return_balance (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c)
    (xx : ap_value Q e o x x a)
    (read : DiagonalEnergy Q e o K L r s x m p T S E) :
    RadialLe Q e o e m ∧ ro_less Q e o a m ∧ am_mul Q e o m p e ∧
    ro_positive Q e o T ∧ ro_positive Q e o S ∧
    (∃ b z, K x x b ∧ ap_value Q e o b b m ∧ Q b z ∧ L b z o ∧
      NearestContact Q e o (SameRow Q b) z p) ∧
    ∃ F G i j A N U V h, CoupledModes Q e o K L r s m p T S F G i j A N U V ∧
      am_mul Q e o r E h ∧ IntrinsicSum Q h G c := by
  obtain ⟨b,z,D,C,u,v,xb,bb,near,
    ⟨y,W,j,A,G,N,I,outer,yw,ti⟩,⟨y',W',j',A',G',N',I',inner,yw',si⟩,
    ss,tt,α,β,ud,vc,sum⟩ := read
  obtain ⟨em,am',mp,hit,blank⟩ := thermal_return_inverse w ee kc lp xx xb bb near
  have pm := (ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp (ro_unit w)) em)
  have pt := thermal_return_positive w kc lp two three outer pm
  have ps := thermal_return_positive w kc lp two three inner (inverse_positive w pm mp)
  obtain ⟨F,H,i,l,R,J,U,V,pair⟩ :=
    thermal_coupled_exists w outer am_refl inner am_refl pt ps
  obtain ⟨_,_,_,_,_,_,_,h,tt',ss',_,_,_,_,hot,cold,ud',vc',sum',ee',hg,_⟩ :=
    thermal_spread_balance w two three four mp pair
  have dd := thermal_spread_energy_same w two three
    (m:=m) (T:=T) (D:=D) ⟨y,W,m,j,A,G,N,I,outer,am_refl,yw,ti⟩ hot am_refl
  have cc := thermal_spread_energy_same w two three
    (m:=p) (T:=S) (D:=C) ⟨y',W',p,j',A',G',N',I',inner,am_refl,yw',si⟩ cold am_refl
  have left := am_congr w ud ud' ((an_group w).single ss ss') dd
  have right := am_congr w vc vc' ((an_group w).single tt tt') cc
  have agree := (an_group w).single ((ag_rows w left right am_refl).mp sum) sum'
  exact ⟨em,am',mp,pt,ps,⟨b,z,xb,bb,hit,blank,near⟩,F,H,i,l,R,J,U,V,h,pair,
    am_move w ((ri_double w two).mpr ee') am_refl (am_rev agree) am_refl,hg⟩

#print axioms thermal_return_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
