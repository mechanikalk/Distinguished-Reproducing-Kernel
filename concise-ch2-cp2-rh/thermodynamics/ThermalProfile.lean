import ThermalCoordinate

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

/-- Compare the transported widths of two powers of the same
    coordinate. The difference can have either sign. -/
def WidthLoss (Q : X → X → Prop) (e o u i m k : X) : Prop :=
  ∃ I C, WidthUnits Q e o u i I ∧ WidthUnits Q e o u m C ∧ IntrinsicSum Q C k I

theorem thermal_loss (w : rw_marked Q e o f M D P)
    (ui : rpow_at Q e o u i A) (um : rpow_at Q e o u m C) :
    ∃ k, WidthLoss Q e o u i m k ∧
      (∀ l, WidthLoss Q e o u i m l ↔ SameRow Q l k) ∧
      ∀ d, IntrinsicSum Q u d e → ∃ g, am_mul Q e o d k g ∧ IntrinsicSum Q A g C := by
  obtain ⟨I,wi⟩ := thermal_width_units w ui.1 (rpow_count ui)
  obtain ⟨H,wh⟩ := thermal_width_units w um.1 (rpow_count um)
  obtain ⟨k,hk⟩ := (an_group w).reversible.onto H I
  refine ⟨k,⟨I,H,wi,wh,hk⟩,?_,?_⟩
  · intro l
    constructor
    · rintro ⟨J,G,wj,wg,gl⟩
      exact (an_group w).cancel ((ag_rows w (thermal_width_single w um wg wh) am_refl
        (thermal_width_single w ui wj wi)).mp gl) hk am_refl
    exact fun lk => ⟨I,H,wi,wh,(ag_rows w am_refl (am_rev lk) am_refl).mp hk⟩
  intro d ud
  have rd := az_diff_axis w ui.1 am_unit ud
  obtain ⟨a,di,_⟩ := am_total w rd I
  obtain ⟨b,dh,_⟩ := am_total w rd H
  obtain ⟨g,dk,_⟩ := am_total w rd k
  exact ⟨g,dk,az_difference w (an_swap w (thermal_width_factor w ud ui wi di))
    (an_swap w (thermal_width_factor w ud um wh dh)) (ag_distrib w hk dh dk di)⟩

/-- Evaluate this same coefficient at the identity, where the
    unscaled difference of the two powers vanishes. -/
theorem thermal_loss_unit (w : rw_marked Q e o f M D P)
    (ci : rc_count Q e o i) (cm : rc_count Q e o m) :
    ∃ k, WidthLoss Q e o e i m k ∧ (∀ l, WidthLoss Q e o e i m l ↔ SameRow Q l k) ∧
      IntrinsicSum Q m k i := by
  obtain ⟨k,loss,only,_⟩ := thermal_loss w (rpow_unit w ci) (rpow_unit w cm)
  refine ⟨k,loss,only,?_⟩
  obtain ⟨I,H,wi,wh,hk⟩ := loss
  exact (ag_rows w (thermal_width_at_unit w am_refl wh) am_refl
    (thermal_width_at_unit w am_refl wi)).mp hk

/-- All three coefficients are measured on the very same shell.
    The two signed losses times 1-u are (1-R)u^m and (1-S)u^j.
    The unsigned width times 1-u is quadrance. -/
theorem thermal_profile (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (bb : IntrinsicSum Q b b n) (nn : IntrinsicSum Q n n j) (jn : IntrinsicSum Q j n m)
    (sa : am_mul Q e o s a i) (step : WeightedStep Q e o K L a b x y q R S V) :
    IntrinsicSum Q S V R ∧ ∃ u T A B C d N k l, ro_positive Q e o u ∧
      rpow_at Q e o u n T ∧ IntrinsicSum Q T q e ∧
      rpow_at Q e o u i A ∧ rpow_at Q e o u j B ∧ rpow_at Q e o u m C ∧
      am_mul Q e o R C A ∧ am_mul Q e o S B A ∧ IntrinsicSum Q u d e ∧
      WidthUnits Q e o u n N ∧ am_mul Q e o d N q ∧
      WidthLoss Q e o u i m k ∧ WidthLoss Q e o u i j l ∧
      (∀ z, WidthUnits Q e o u n z → SameRow Q z N) ∧
      (∀ z, WidthLoss Q e o u i m z ↔ SameRow Q z k) ∧
      (∀ z, WidthLoss Q e o u i j z ↔ SameRow Q z l) ∧
      (∃ g, am_mul Q e o d k g ∧ IntrinsicSum Q A g C) ∧
      (∃ h, am_mul Q e o d l h ∧ IntrinsicSum Q A h B) := by
  obtain ⟨sv,u,T,A,B,C,pu,un,tq,ui,uj,um,rc,sb⟩ :=
    thermal_channels w k' l' two three bb nn jn sa step
  obtain ⟨d,ud⟩ := (an_group w).reversible.onto u e
  obtain ⟨N,wn⟩ := thermal_width_units w un.1 (rpow_count un)
  obtain ⟨v,dn,_⟩ := am_total w (az_diff_axis w un.1 am_unit ud) N
  have dq := am_move w dn am_refl am_refl
    ((an_group w).cancel (thermal_width_factor w ud un wn dn) tq am_refl)
  obtain ⟨k,lk,onlyK,fk⟩ := thermal_loss w ui um
  obtain ⟨l,ll,onlyL,fl⟩ := thermal_loss w ui uj
  exact ⟨sv,u,T,A,B,C,d,N,k,l,pu,un,tq,ui,uj,um,rc,sb,ud,wn,dq,lk,ll,
    fun _ h => thermal_width_single w un h wn,onlyK,onlyL,fk d ud,fl d ud⟩

#print axioms WidthLoss
#print axioms thermal_loss
#print axioms thermal_loss_unit
#print axioms thermal_profile
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
