import ThermalPartitionJoint
import ThermalObservation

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

/-- The actual observed pair supplies count representations for
    both ratios. Each of its energy components belongs to the same
    two modes that calibrate its measured shell total. -/
theorem thermal_observation_totals (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (six : am_mul Q e o s r g) (eu : IntrinsicSum Q e u o)
    (sg : am_mul Q e o s G₁ u) (rw : am_mul Q e o r G₂ u)
    {E' : X → Prop}
    (one : RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h) :
    ∃ a Z₁ Z₂ D C t v, rc_count Q e o a ∧ am_mul Q e o a T m ∧ am_mul Q e o a S e ∧
      ShellTotal Q e o K L a m G₁ G₂ Z₁ ∧ ShellTotal Q e o K L a e G₁ G₂ Z₂ ∧
      IntrinsicSum Q D C V ∧ IntrinsicSum Q T T t ∧ IntrinsicSum Q S S v ∧ IntrinsicSum Q t v e ∧
      (∃ y b c d B H R I, ModeGeometry Q e o K L r s T y b c d B H R ∧
        IntrinsicSum Q r B I ∧ am_mul Q e o T I D ∧ am_mul Q e o g Z₁ H) ∧
      ∃ y b c d B H R I, ModeGeometry Q e o K L r s S y b c d B H R ∧
        IntrinsicSum Q r B I ∧ am_mul Q e o S I C ∧ am_mul Q e o g Z₂ H := by
  obtain ⟨cm,nm,_,_,_,mp,_⟩ := thermal_observation_read w ee kc lp two three five one
  obtain ⟨_,_,_,⟨_,_,_,_,pair⟩,_⟩ := one
  obtain ⟨⟨t,v,tt,ss,tv⟩,unique⟩ := thermal_coupled_complement w two mp pair
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,top,near,_,_,_,_,_,later,_⟩ :=
    thermal_coupled_at w kc lp two three five cm nm mp
  obtain ⟨eqT,eqS⟩ := unique _ _ _ _ _ _ _ _ _ _ later
  obtain ⟨b,a,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mb,bb,ca,am',ae',early,close,_⟩ :=
    thermal_contact_fit w kc lp two three five cm nm mp
  have atm := am_move w am' am_refl (am_trans (thermal_peak_ratio_unique w top early) (am_rev eqT)) am_refl
  have ase := am_move w ae' am_refl (am_trans (thermal_peak_ratio_unique w near close) (am_rev eqS)) am_refl
  obtain ⟨j,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  have low := thermal_add_lt w (roc_next w mb) (roc_next w mb) mm bb
  have eb : ro_less Q e o e b := ⟨m,⟨roc_nonnegative w cm,nm⟩,an_swap w mb⟩
  have high := thermal_add_lt w eb eb two bb
  obtain ⟨_,_,Z₁,hot,_,ht⟩ := thermal_cut_finite w kc lp ca cm nm mm low two three eu sg rw
  obtain ⟨_,_,Z₂,cold,_,ct⟩ := thermal_cut_finite w kc lp ca (count_one w) (am_one_live w) two high
    two three eu sg rw
  obtain ⟨y,F,c,d,B,H,R,y',F',c',d',B',H',R',I,I',_,_,D,C,
    outer,_,inner,_,_,_,_,_,_,_,yf,yf',_,_,_,ti,si,sum⟩ := pair
  obtain ⟨ec,ed,cd,_⟩ := thermal_geometry_read w outer
  obtain ⟨ec',ed',cd',_⟩ := thermal_geometry_read w inner
  exact ⟨a,Z₁,Z₂,D,C,t,v,ca,atm,ase,(ht _).mpr am_refl,(ct _).mpr am_refl,sum,tt,ss,tv,
    ⟨y,F,c,d,B,H,R,I,outer,raq_medial w ec ed two cd yf,ti,
      (thermal_mass_radii w kc lp two three five six ca cm nm mm low atm outer hot).2.2⟩,
    y',F',c',d',B',H',R',I',inner,raq_medial w ec' ed' two cd' yf',si,
    (thermal_mass_radii w kc lp two three five six ca (count_one w) (am_one_live w)
      two high ase inner cold).2.2⟩

#print axioms thermal_observation_totals
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
