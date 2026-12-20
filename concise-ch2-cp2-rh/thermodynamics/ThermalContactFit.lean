import ThermalReciprocalCell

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

/-- Read the two extrema with the same amplitude count. Both ratios
    are selected by the geometry. The exact joint cold test and its
    equality case follow from the measured product, with any scalar gain. -/
theorem thermal_contact_fit (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mp : am_mul Q e o m p e) :
    ∃ h a T S v t x W i j A G N H F z,
      IntrinsicSum Q m e h ∧ IntrinsicSum Q h h a ∧ rc_count Q e o a ∧
      am_mul Q e o a T m ∧ am_mul Q e o a S e ∧
      PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
      ro_positive Q e o T ∧ ro_positive Q e o S ∧
      IntrinsicSum Q T T v ∧ IntrinsicSum Q S S t ∧ IntrinsicSum Q v t e ∧
      (SameRow Q S T ↔ SameRow Q m e) ∧ (ro_less Q e o S T ↔ ro_less Q e o e m) ∧
      ModeGeometry Q e o K L r s S x W i j A G N ∧ SameRow Q i p ∧
      ro_positive Q e o i ∧ ro_positive Q e o j ∧
      IntrinsicSum Q e H N ∧ am_mul Q e o r A F ∧ IntrinsicSum Q F H z ∧
      am_mul Q e o m z k ∧
      (∀ g, rc_count Q e o g →
        ∃ l u z' t', EntropyBand Q e o A N l u ∧ IntrinsicSum Q l z' u ∧
          am_mul Q e o g z' t' ∧ ro_less Q e o t' e) ∧
      ∀ g, ro_positive Q e o g →
        ∃ C D' E B, am_mul Q e o g A C ∧ am_mul Q e o g H D' ∧
          am_mul Q e o g z E ∧ am_mul Q e o g k B ∧ ro_positive Q e o C ∧
          ro_less Q e o C D' ∧ ro_less Q e o D' E ∧
          (ro_less Q e o E e ↔ ro_less Q e o B m) ∧
          (SameRow Q E e ↔ SameRow Q B m) ∧ (ro_less Q e o e E ↔ ro_less Q e o m B) := by
  obtain ⟨h,a,T,_,_,_,_,_,_,_,v,t,mh,hh,ca,atm,pt,_,_,_,_,_,tt,vt,ht,_,_,top,_⟩ :=
    thermal_peak_modes w k' l' two three five cm nm
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  have eh : ro_less Q e o e h := ⟨m,pm,an_swap w mh⟩
  have ra := thermal_add_lt w eh eh two hh
  have ph := ro_rise w pm.1 (ro_unit w) mh
  have pa := ro_rise w ph.1 ph hh
  obtain ⟨S,_,_,_,x,W,i,j,A,G,_,N,_,H,F,z,_,_,ase,ps,_,_,geo,_,_,_,_,_,en,_,pi,pj,
    _,_,_,rf,fh,ki,rw,nj,sx,form,_,gain,_⟩ :=
    thermal_mode_record w k' l' two three five ca (count_one w) (am_one_live w) two ra
  obtain ⟨ss,ip,near⟩ := thermal_reciprocal_cell w two three mh hh pm mp ht ase ps geo
  have mi := am_move w mp am_refl (am_rev ip) am_refl
  have mz := raq_cross w ki mi (am_one_right w (ad_axis w ki))
  obtain ⟨c,_,cc,nc⟩ := thermal_count_ceiling w two three ca (count_one w) two ra ase geo rw nj sx
  refine ⟨h,a,T,S,v,t,x,W,i,j,A,G,N,H,F,z,mh,hh,ca,atm,ase,top,near,pt,ps,tt,ss,vt,
    ⟨fun eq => (am_cancel w pa.2 atm ase).mp (am_rev eq),
      fun eq => am_rev ((am_cancel w pa.2 atm ase).mpr eq)⟩,ro_dilate w pa ase atm,
    geo,ip,pi,pj,en,rf,fh,mz,fun _ cg => thermal_entropy_precision w k' l' form cc nc cg A,?_⟩
  intro g pg
  obtain ⟨B,gk,_⟩ := am_total w (am_star_axis w (ro_self w pg.1)) k
  obtain ⟨I,eb⟩ := (an_group w).reversible.toProbeSum.total e B
  obtain ⟨c',ir,_⟩ := am_total w (an_sum_axis w am_unit
    (am_closed w gk (ad_axis w ki)) eb) r
  obtain ⟨E,C,D',gz,ga,gh,pc,cd,de,_⟩ := gain g B I c' pg gk eb ir
  have me := raq_cross w gz mz gk
  have mm := am_one_right w (ad_axis w mz)
  exact ⟨C,D',E,B,ga,gh,gz,gk,pc,cd,de,ro_dilate w pm me mm,
    am_cancel w pm.2 me mm,ro_dilate w pm mm me⟩

#print axioms thermal_contact_fit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
