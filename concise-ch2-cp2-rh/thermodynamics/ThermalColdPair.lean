import ThermalVariation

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

/-- For every count resolution the same cutoff works for
    every larger amplitude count. It is itself an admitted
    positive reading, with unit scaled joint excess. -/
theorem thermal_cold_pair (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k) (ck : rc_count Q e o k) (pk : ro_positive Q e o k)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o) :
    ∃ d g I c, IntrinsicSum Q b b d ∧ am_mul Q e o m k g ∧ IntrinsicSum Q e g I ∧
      am_mul Q e o I d c ∧ rc_count Q e o c ∧ ro_less Q e o d c ∧
      (∃ a, rc_count Q e o a ∧ ro_less Q e o c a) ∧
      (∃ T x W p q A G N H F z, am_mul Q e o c T b ∧
        ModeGeometry Q e o K L r s T x W p q A G N ∧ IntrinsicSum Q e H N ∧
        am_mul Q e o r A F ∧ IntrinsicSum Q F H z ∧ am_mul Q e o m z e) ∧
      ∀ a, rc_count Q e o a → ro_less Q e o c a →
        ∃ T x W p q A G N H i j, am_mul Q e o a T b ∧
          ModeGeometry Q e o K L r s T x W p q A G N ∧ IntrinsicSum Q e H N ∧
          am_mul Q e o m A i ∧ am_mul Q e o m H j ∧ ro_positive Q e o i ∧
          ro_less Q e o i j ∧ ro_less Q e o j e := by
  obtain ⟨d,g,I,c,a,bd,mk,eg,ic,cc,dc,ca,lt⟩ := thermal_gain_counts w ck pk cm nm cb nb
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  refine ⟨d,g,I,c,bd,mk,eg,ic,cc,dc,⟨a,ca,lt⟩,?_,?_⟩
  · obtain ⟨T,_,_,_,x,W,p,q,A,G,_,N,_,H,F,z,_,_,ct,_,_,_,geo,_,_,_,_,_,en,_,_,_,_,_,_,
      ra,fh,_,_,_,_,_,_,gain,_⟩ := thermal_mode_record w k' l' two three five cc cb nb bd dc
    obtain ⟨h,_,_,mz,_,_,_,_,_,_,unit,_⟩ := gain m g I c pm mk eg ic
    exact ⟨T,x,W,p,q,A,G,N,H,F,z,ct,geo,en,ra,fh,am_move w mz am_refl am_refl (unit.mpr am_refl)⟩
  intro a' ca' lt'
  obtain ⟨T,_,_,_,x,W,p,q,A,G,_,N,_,H,_,_,_,_,atb,_,_,_,geo,_,_,_,_,_,en,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,gain,_⟩ := thermal_mode_record w k' l' two three five ca' cb nb bd (ro_trans w dc lt')
  obtain ⟨h,i,j,_,ma,mh,pi,ij,jh,cut,_⟩ := gain m g I c pm mk eg ic
  exact ⟨T,x,W,p,q,A,G,N,H,i,j,atb,geo,en,ma,mh,pi,ij,ro_trans w jh (cut.mpr lt')⟩

#print axioms thermal_cold_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
