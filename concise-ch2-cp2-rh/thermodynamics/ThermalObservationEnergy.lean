import ThermalEnergyDeficit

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

/-- The two components are the actual raw readings from the paired
    forms. The first exceeds half the peak radius squared. The
    second passes every positive gain up to that same peak. -/
theorem thermal_observation_energy (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G₁ u) (rw : am_mul Q e o r G₂ u)
    {E' : X → Prop} (ni : ¬ SameRow Q i o)
    (one : RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h) :
    rc_count Q e o m ∧ RadialLe Q e o i m ∧ am_mul Q e o m p e ∧
    ∃ a Z₁ Z₂ D C A₁ A₂ B₁ B₂ C₁ C₂,
      rc_count Q e o a ∧ am_mul Q e o a T m ∧ am_mul Q e o a S e ∧
      ShellTotal Q e o K L a m G₁ G₂ Z₁ ∧ ShellTotal Q e o K L a e G₁ G₂ Z₂ ∧
      ro_positive Q e o Z₁ ∧ ro_positive Q e o Z₂ ∧ IntrinsicSum Q D C V ∧
      (∃ y b c d F H R I, ModeGeometry Q e o K L r s T y b c d F H R ∧
        SameRow Q c m ∧ IntrinsicSum Q y b I ∧ am_mul Q e o T I D) ∧
      (∃ y b c d F H R I, ModeGeometry Q e o K L r s S y b c d F H R ∧
        SameRow Q c p ∧ IntrinsicSum Q y b I ∧ am_mul Q e o S I C) ∧
      ro_positive Q e o D ∧ ro_less Q e o D m ∧ ro_positive Q e o C ∧ ro_less Q e o C p ∧
      am_mul Q e o r D A₁ ∧ am_mul Q e o s Z₁ B₁ ∧ am_mul Q e o r m C₁ ∧
      IntrinsicSum Q A₁ B₁ C₁ ∧ ro_less Q e o m A₁ ∧
      am_mul Q e o r C A₂ ∧ am_mul Q e o s Z₂ B₂ ∧ am_mul Q e o r p C₂ ∧
      IntrinsicSum Q A₂ B₂ C₂ ∧ ro_less Q e o p A₂ ∧
      ∀ g, ro_positive Q e o g → RadialLe Q e o g m →
        ∃ y, am_mul Q e o g C y ∧ ro_positive Q e o y ∧ ro_less Q e o y e := by
  obtain ⟨cm,nm,_,_,_,mp,_⟩ := thermal_observation_read w ee kc lp two three five one
  obtain ⟨run,peak,_,⟨_,_,_,_,pair⟩,_⟩ := one
  have im := (thermal_retained_count w kc lp ni run peak).2.2
  obtain ⟨_,unique⟩ := thermal_coupled_complement w two mp pair
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,top,near,_,_,_,_,_,later,_⟩ :=
    thermal_coupled_at w kc lp two three five cm nm mp
  obtain ⟨eqT,eqS⟩ := unique _ _ _ _ _ _ _ _ _ _ later
  obtain ⟨b,a,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mb,bb,ca,am',ae',early,close,_⟩ :=
    thermal_contact_fit w kc lp two three five cm nm mp
  have atm := am_move w am' am_refl (am_trans (thermal_peak_ratio_unique w top early) (am_rev eqT)) am_refl
  have ase := am_move w ae' am_refl (am_trans (thermal_peak_ratio_unique w near close) (am_rev eqS)) am_refl
  obtain ⟨_,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  have low := thermal_add_lt w (roc_next w mb) (roc_next w mb) mm bb
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  have eb : ro_less Q e o e b := ⟨m,pm,an_swap w mb⟩
  have high := thermal_add_lt w eb eb two bb
  obtain ⟨y,F,c,d,B,H,R,y',F',c',d',B',H',R',I,I',_,_,D,C,
    outer,cm',inner,cp,_,_,_,_,_,_,yf,yf',_,_,_,ti,si,sum⟩ := pair
  obtain ⟨Z₁,A₁,B₁,C₁,hot,pz,pd,dm,rd,sz,rm,add,half⟩ :=
    thermal_energy_deficit w kc lp two three five eu sg rw ca cm nm mm low atm outer cm' yf ti
  obtain ⟨Z₂,A₂,B₂,C₂,cold,pz',pc,lt,rc,sz',rp,add',half'⟩ :=
    thermal_energy_deficit w kc lp two three five eu sg rw ca (count_one w) (am_one_live w)
      two high ase inner cp yf' si
  refine ⟨cm,im,mp,a,Z₁,Z₂,D,C,A₁,A₂,B₁,B₂,C₁,C₂,ca,atm,ase,hot,cold,pz,pz',sum,
    ⟨y,F,c,d,B,H,R,I,outer,cm',yf,ti⟩,⟨y',F',c',d',B',H',R',I',inner,cp,yf',si⟩,
    pd,dm,pc,lt,rd,sz,rm,add,half,rc,sz',rp,add',half',?_⟩
  intro g pg gm
  obtain ⟨t,mc,_⟩ := am_total w (ad_axis w mp) C
  obtain ⟨v,gc,_⟩ := am_total w (am_star_axis w (ro_self w pg.1)) C
  have ax := am_star_axis w (ro_self w pc.1)
  have le := thermal_le_scale w pc.1 gm (aq_comm w gc ax) (aq_comm w mc ax)
  exact ⟨v,gc,ro_times w pg pc gc,thermal_le_lt w le ((ro_dilate w pm mc mp).mp lt)⟩

#print axioms thermal_observation_energy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
