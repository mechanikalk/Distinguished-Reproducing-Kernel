import ThermalLeastUpper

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

/-- All emitted readings are strictly below the total. For each
    positive scalar tolerance the geometry supplies an actual
    diagonal output inside that tolerance. -/
theorem thermal_emitted_cut (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {T : X → X → X → X → Prop}
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bb : IntrinsicSum Q b b n) (low : ro_less Q e o n a)
    (py : ro_positive Q e o Y) (pb : ro_positive Q e o B)
    (pz : ro_positive Q e o Z) (zb : IntrinsicSum Q Z B Y)
    (cover : ChannelCoverage Q e o K L a b T) (rep : ReportsFrom Q e o K L a b Y B T) :
    (∀ A, EmittedLoss Q e o K L a b T A → ro_less Q e o A Z) ∧
    (∀ h, ro_positive Q e o h → ∃ A d, EmittedLoss Q e o K L a b T A ∧
      IntrinsicSum Q A d Z ∧ ro_positive Q e o d ∧ ro_less Q e o d h) ∧
    ∀ c, (∀ A, EmittedLoss Q e o K L a b T A → RadialLe Q e o A c) ↔ RadialLe Q e o Z c := by
  have strict : ∀ A, EmittedLoss Q e o K L a b T A → ro_less Q e o A Z := by
    rintro A ⟨_,x,y,q,R,S,V,I,F,_,step,hit,af⟩
    have pair := rep R S ⟨x,y,q,V,step⟩ I F hit
    obtain ⟨_,_,d,_,_,_,ad,pd,_⟩ := thermal_report_gap w k' l' nb pz pb zb step pair af
    exact ⟨d,pd,ad⟩
  have close : ∀ h, ro_positive Q e o h → ∃ A d, EmittedLoss Q e o K L a b T A ∧
      IntrinsicSum Q A d Z ∧ ro_positive Q e o d ∧ ro_less Q e o d h := by
    intro h ph
    obtain ⟨j,pj,hj,_⟩ := thermal_divide w ph py
    obtain ⟨t,jj,_⟩ := am_total w (am_star_axis w (ro_self w pj.1)) j
    obtain ⟨z,x,d,_,_,_,_,_,_,kx,kd,_,td,ed,_⟩ :=
      thermal_far w k' l' ca cb ph (ro_times w pj pj jj)
    obtain ⟨y,q,R,S,V,step⟩ := thermal_step_exists w k' l' ca cb x
    have meas : MeasuredChannels Q e o K L a b R S := ⟨x,y,q,V,step⟩
    obtain ⟨I,F,hit⟩ := cover R S meas
    obtain ⟨A,fa⟩ := (an_group w).reversible.onto F I
    have af := an_swap w fa
    obtain ⟨_,_,l,ry,_,_,al,pl,lr⟩ :=
      thermal_report_gap w k' l' nb pz pb zb step (rep R S meas I F hit) af
    have rh := thermal_far_transfer w k' bb low ph pj hj jj kd ed td step ry
    exact ⟨A,l,⟨z,x,y,q,R,S,V,I,F,kx,step,hit,af⟩,al,pl,ro_trans w lr rh⟩
  exact ⟨strict,close,thermal_least_upper w strict close⟩

#print axioms thermal_emitted_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
