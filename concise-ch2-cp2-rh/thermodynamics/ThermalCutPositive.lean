import ThermalCutOther
import ThermalRawShell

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

/-- The raw interval and the lower endpoint of the existing window
    give strict positivity on every nonidentity step, at all counts. -/
theorem thermal_cut_positive (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {T : X → X → X → X → Prop}
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u)
    (nb : ¬ SameRow Q b o) (win : ChannelWindow Q e o K L a b G W T)
    (nx : ¬ SameRow Q x o) (step : WeightedStep Q e o K L a b x y q R S V)
    (pair : T R S I F) (af : IntrinsicSum Q A F I) : ro_positive Q e o A := by
  have copy := step
  obtain ⟨_,_,_,_,_,H,t,E,C,J,p,_,v,rx,row,px,_,_,hb,_,_,_,_,pa,ve,_,_⟩ := step
  obtain ⟨i,xx,_⟩ := ap_total w x x
  have ei := (shell_equations (m:=o) w xx).1.mp rx.1
  have pi : ro_positive Q e o i := ⟨ro_diag w xx,fun io => nx ((ah_anisotropic w xx).mp io)⟩
  have eh := rpow_above w ⟨i,pi,ei⟩ hb nb
  obtain ⟨_,U,N,_,raw,_,_,sign,j,_,_,_,_,_,_,yy,ej,_⟩ :=
    thermal_raw_shell w k' l' two three eu sg rw row
  have ny : ¬ SameRow Q y o := fun yo =>
    ro_strict w eh ((rc_add_zero w ((ah_anisotropic w yy).mpr yo)).mp ej)
  have pv := rpow_positive w ((thermal_amplitude w k' rx.2.2.1).2 p px).1 pa
  obtain ⟨l,vl,_⟩ := am_total w (ad_axis w ve) U
  have la := (win x y q R S V H t E C J v U N A F I l nx copy row ve raw pair af vl).1
  exact (ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp
    (ro_times w pv (sign ny).1 vl)) la)

#print axioms thermal_cut_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
