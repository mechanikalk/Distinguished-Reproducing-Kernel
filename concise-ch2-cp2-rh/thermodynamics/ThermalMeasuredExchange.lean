import ThermalChannelGain
import ThermalOutputObserved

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

/-- At every ordered pair of actual observations the outward
    increase exceeds the contact loss. Both use the same change
    in temperature and the changes in their actual shell totals. -/
theorem thermal_measured_exchange (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (six : am_mul Q e o s r g) (eu : IntrinsicSum Q e u o)
    (sg : am_mul Q e o s G₁ u) (rw : am_mul Q e o r G₂ u)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {E' H' : X → Prop} {T' S' A' N' U' V' l' h' : X}
    (one : RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h)
    (other : RetainedObservation Q e o K L r s k j H' y v n q T' S' A' N' U' V' l' h')
    (ij : ro_less Q e o i j) :
    ∃ a b Z₁ Z₂ A₁ A₂ D C F G k' J R Y Z H I P B' l₁ t₁ l₂ t₂ δ,
      rc_count Q e o a ∧ rc_count Q e o b ∧
      am_mul Q e o a T m ∧ am_mul Q e o a S e ∧ am_mul Q e o b T' n ∧ am_mul Q e o b S' e ∧
      ShellTotal Q e o K L a m G₁ G₂ Z₁ ∧ ShellTotal Q e o K L a e G₁ G₂ Z₂ ∧
      ShellTotal Q e o K L b n G₁ G₂ A₁ ∧ ShellTotal Q e o K L b e G₁ G₂ A₂ ∧
      IntrinsicSum Q D C V ∧ IntrinsicSum Q F G V' ∧
      ro_positive Q e o k' ∧ IntrinsicSum Q T k' T' ∧ IntrinsicSum Q S' k' S ∧
      IntrinsicSum Q D J F ∧ IntrinsicSum Q G R C ∧ ro_positive Q e o J ∧ ro_positive Q e o R ∧
      am_mul Q e o Y Z₁ A₁ ∧ am_mul Q e o Z A₂ Z₂ ∧
      EntropyBand Q e o P Y l₁ t₁ ∧ am_mul Q e o T' l₁ J ∧ am_mul Q e o T t₁ J ∧
      EntropyBand Q e o B' Z l₂ t₂ ∧ am_mul Q e o S l₂ R ∧ am_mul Q e o S' t₂ R ∧
      am_mul Q e o k' H J ∧ am_mul Q e o k' I R ∧ ro_positive Q e o I ∧ ro_less Q e o I H ∧
      ro_positive Q e o δ ∧ IntrinsicSum Q V δ V' ∧ IntrinsicSum Q R δ J := by
  obtain ⟨a,Z₁,Z₂,D,C,t,w₁,ca,atm,ase,hot,cold,dc,tt,ss,tu,outer,inner⟩ :=
    thermal_observation_totals w ee kc lp two three five six eu sg rw one
  obtain ⟨b,A₁,A₂,F,G,t',w₂,cb,btn,bse,hot',cold',fg,tt',ss',tu',outer',inner'⟩ :=
    thermal_observation_totals w ee kc lp two three five six eu sg rw other
  obtain ⟨_,_,_,_,_,_,pt,ps,_⟩ := thermal_observation_read w ee kc lp two three five one
  obtain ⟨_,_,_,_,_,_,pt',ps',_⟩ := thermal_observation_read w ee kc lp two three five other
  obtain ⟨_,_,_,_,_,⟨k',pk,th⟩,_,_,rise⟩ :=
    thermal_observation_growth w ee kc lp two three five four nine one other ij
  have sh := thermal_ratio_exchange w two ss' tt' (an_swap w tu') ss tt (an_swap w tu) th
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pg := ro_times w (ro_rise w pr.1 (ro_unit w) three) pr six
  obtain ⟨J,H,Y,P,l₁,t₁,dj,pj,_,kh,yz,eb,tl,tu₁⟩ :=
    thermal_channel_gain w kc lp two three pg pt' pt pk th outer' outer
  obtain ⟨R,I,Z,B',l₂,t₂,gr,pp,pi,ki,za,ec,sl,su⟩ :=
    thermal_channel_gain w kc lp two three pg ps ps' pk sh inner inner'
  obtain ⟨ih,δ,pδ,vδ,rδ⟩ := thermal_channel_balance w dc fg dj gr rise pk kh ki
  exact ⟨a,b,Z₁,Z₂,A₁,A₂,D,C,F,G,k',J,R,Y,Z,H,I,P,B',l₁,t₁,l₂,t₂,δ,ca,cb,atm,ase,btn,bse,
    hot,cold,hot',cold',dc,fg,pk,th,sh,dj,gr,pj,pp,yz,za,eb,tl,tu₁,ec,sl,su,kh,ki,pi,ih,pδ,vδ,rδ⟩

#print axioms thermal_measured_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
