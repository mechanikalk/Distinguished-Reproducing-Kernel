import ThermalPositiveLoss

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

/-- The actual weighted readings coincide at the origin and are
    strictly ordered elsewhere, including an amplitude count of zero. -/
theorem thermal_step_order (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (nb : ¬ SameRow Q b o) (step : WeightedStep Q e o K L a b x y q R S V) :
    (SameRow Q x o → SameRow Q S R) ∧ (¬ SameRow Q x o → ro_less Q e o S R) := by
  obtain ⟨h,t,d,c,g,H,T,E,C,J,p,z,v,rx,ry,px,_,_,hb,_,_,_,_,pa,ve,vc,_⟩ := step
  obtain ⟨r,xx,_⟩ := ap_total w x x
  have er := (shell_equations (m:=o) w xx).1.mp rx.1
  obtain ⟨_,hh,hc,_⟩ := thermal_coefficients w k' l' ry
  have ph := compact_positive w ry.1
  constructor
  · intro xo
    have eh := (rc_add_zero w ((ah_anisotropic w xx).mpr xo)).mp er
    have first := rpow_congr w (rpow_unit w (rpow_count hb)) hb eh am_refl
    exact am_congr w vc ve am_refl (am_congr w am_one_left hc first am_refl)
  intro nx
  have pr : ro_positive Q e o r := ⟨ro_diag w xx,fun ro => nx ((ah_anisotropic w xx).mp ro)⟩
  have high := rpow_above w ⟨r,pr,er⟩ hb nb
  have pc := ro_times w ph ph hh
  have ch := aq_comm w hc (am_closed w hh (ad_axis w hh))
  have ce := (ro_dilate w pc (am_one_right w (ad_axis w ch)) ch).mp high
  have pp := ((thermal_amplitude w k' rx.2.2.1).2 p px).1
  exact (ro_dilate w (rpow_positive w pp pa) vc ve).mp ce

/-- Cancel a common power using the recovered difference count. -/
theorem thermal_cancel_power (w : rw_marked Q e o f M D P)
    (pu : ro_positive Q e o u) (ui : rpow_at Q e o u i A)
    (um : rpow_at Q e o u m C) (rc : am_mul Q e o R C A)
    (mk : IntrinsicSum Q m k i) (pk : ro_positive Q e o k) :
    rpow_at Q e o u k R := by
  obtain ⟨v,cv,_,mv⟩ := (roc_gap w (rpow_count um) (rpow_count ui)).mp ⟨k,pk,mk⟩
  have ck := count_move w cv ((an_group w).cancel mv mk am_refl)
  obtain ⟨p,_,up,_⟩ := rpow_total w ui.1 ck
  have cp := (rpow_add_iff w um up mk).mp ui
  have eq := (am_cancel w (rpow_positive w pu um).2 cp
    (aq_comm w rc (rpow_axis w um))).mpr am_refl
  exact rpow_move w up am_refl am_refl eq

/-- Positivity for the calibrated pair on every actual shell,
    including the precise vanishing statement at the identity. -/
theorem thermal_weight_sign (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (bb : IntrinsicSum Q b b n) (nn : IntrinsicSum Q n n j) (jn : IntrinsicSum Q j n m)
    (sa : am_mul Q e o s a i) (mk : IntrinsicSum Q m k i) (jl : IntrinsicSum Q j l i)
    (kn : IntrinsicSum Q k n l) (pn : ro_positive Q e o n) (pk : ro_positive Q e o k)
    (ky : am_mul Q e o k Y n) (lb : am_mul Q e o l B n)
    (nb : ¬ SameRow Q b o) (step : WeightedStep Q e o K L a b x y q R S V)
    (loss : StepLoss Q e o R S Y B A F) :
    (SameRow Q x o → SameRow Q A o ∧ SameRow Q F o) ∧
    (¬ SameRow Q x o → ro_positive Q e o A ∧ ro_positive Q e o F) := by
  obtain ⟨_,u,T,U,H,C,pu,un,_,ui,uj,um,rc,sb⟩ := thermal_channels w k' l' two three bb nn jn sa step
  have uk := thermal_cancel_power w pu ui um rc mk pk
  have ul := thermal_cancel_power w pu ui uj sb jl (ro_rise w pk.1 pn kn)
  obtain ⟨zero,live⟩ := thermal_step_order w k' l' nb step
  obtain ⟨same,less⟩ := thermal_positive_loss w pu uk ul pk pn (rpow_count un) kn ky lb loss
  exact ⟨fun h => same (zero h),fun h => less (live h)⟩

#print axioms thermal_step_order
#print axioms thermal_cancel_power
#print axioms thermal_weight_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
