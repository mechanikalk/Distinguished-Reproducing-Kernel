import ThermalMassPoint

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

/-- One tolerance yields a threshold valid at every later diagonal.
    The threshold need not itself be a count or a table entry. -/
theorem thermal_mass_threshold (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {T : X → X → X → X → Prop}
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a)
    (py : ro_positive Q e o Y) (pb : ro_positive Q e o B) (pz : ro_positive Q e o Z)
    (zb : IntrinsicSum Q Z B Y)
    (cover : ChannelCoverage Q e o K L a b T) (rep : ReportsFrom Q e o K L a b Y B T)
    (ph : ro_positive Q e o h) :
    ∃ t, ro_positive Q e o t ∧ ∀ x D', K x x D' → ro_less Q e o e D' → ro_less Q e o t D' →
      ∃ A u, ShellLossAt Q e o K L a b T x A ∧ IntrinsicSum Q A u Z ∧
        ro_positive Q e o u ∧ ro_less Q e o u h := by
  obtain ⟨j,pj,hj,_⟩ := thermal_divide w ph py
  obtain ⟨t,jj,_⟩ := am_total w (am_star_axis w (ro_self w pj.1)) j
  refine ⟨t,ro_times w pj pj jj,?_⟩
  intro x D' kd ed td
  obtain ⟨y,q,R,S,V,step⟩ := thermal_step_exists w k' l' ca cb x
  have meas : MeasuredChannels Q e o K L a b R S := ⟨x,y,q,V,step⟩
  obtain ⟨I,F,hit⟩ := cover R S meas
  obtain ⟨A,fa⟩ := (an_group w).reversible.onto F I
  have af := an_swap w fa
  obtain ⟨_,_,u,ry,_,_,au,pu,ur⟩ :=
    thermal_report_gap w k' l' nb pz pb zb step (rep R S meas I F hit) af
  have rh := thermal_far_transfer w k' bd low ph pj hj jj kd ed td step ry
  exact ⟨A,u,⟨y,q,R,S,V,I,F,step,hit,af⟩,au,pu,ro_trans w ur rh⟩

#print axioms thermal_mass_threshold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
