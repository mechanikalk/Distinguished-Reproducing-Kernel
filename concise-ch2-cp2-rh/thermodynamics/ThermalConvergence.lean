import ThermalExponent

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

/-- At a fixed measured step with positive balance, count tolerances
    are precisely the cold test on its starting point. Arbitrary
    scalar tolerances detect cofinality of this diagonal's powers. -/
theorem thermal_convergence (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∀ a b x y q R S V, ¬ SameRow Q a o → ¬ SameRow Q b o → ¬ SameRow Q x o →
      WeightedStep Q e o K L a b x y q R S V →
      ∀ B Z, ro_positive Q e o B → ro_positive Q e o Z → StepBalance Q e o q R S V B Z →
      ((∀ m, rc_count Q e o m → ¬ SameRow Q m o → ShellAccuracy Q e o q R S Z m) ↔
        ColdVanishes Q e o K x) ∧
      ∀ d, K x x d →
        ((∀ m, ro_positive Q e o m → ShellAccuracy Q e o q R S Z m) ↔
         ∀ m, ro_positive Q e o m → ∃ k h, rpow_at Q e o d k h ∧ ro_less Q e o m h) := by
  intro a b x y q R S V na nb nx step B Z pb pz bal
  obtain ⟨pq,ps,pv,sv,_,_,_⟩ := thermal_factors w k' l' na nb nx step
  have ok := (thermal_resolvent w pq ps pv sv).1.mpr ⟨B,Z,pb,pz,bal⟩
  have decay := (thermal_factors w k' l' na nb nx step).2.2.2.2.2.1.mp ok
  obtain ⟨_,g,d,p,F,c,_,_,ng,kd,_,_,dg,rr,cf⟩ := thermal_inverse_power w k' l' na nb step decay
  have ed := thermal_above w k' nx kd
  have lower : ∀ m, ro_positive Q e o m → ShellAccuracy Q e o q R S Z m →
      ∃ k h, rpow_at Q e o d k h ∧ ro_less Q e o m h :=
    fun _ pm test => (thermal_power_cover w ed dg ng).mp
      (thermal_accuracy_requires w pq ps pv sv pb pz bal rr cf pm test)
  have upper : ∀ m l, ro_positive Q e o m → IntrinsicSum Q m m l →
      (∃ k h, rpow_at Q e o d k h ∧ ro_less Q e o l h) → ShellAccuracy Q e o q R S Z m := by
    intro m l pm mm high
    obtain ⟨k,h,fk,lh⟩ := (thermal_power_cover w ed dg ng).mpr high
    exact thermal_accuracy_suffices w pq ps pv sv pb pz bal rr cf pm mm fk lh
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,two⟩ := total e e
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) two
  constructor
  · constructor
    · intro hit
      exact (thermal_cold_iff w k' kd two).mpr (lower t pt (hit t (rc_succ (count_one w) two) pt.2))
    intro cold m cm nm
    obtain ⟨k,h,dk,th⟩ := (thermal_cold_iff w k' kd two).mp cold
    obtain ⟨l,mm⟩ := total m m
    obtain ⟨j,kl,_⟩ := am_total w (am_star_axis w (rc_self w (rpow_count dk))) l
    obtain ⟨z,_,hl,_⟩ := rpow_total w (rpow_axis w dk) (count_add w cm cm mm)
    exact upper m l ⟨roc_nonnegative w cm,nm⟩ mm
      ⟨j,z,thermal_iterate w dk hl kl,thermal_dominate w two th hl⟩
  intro d' kd'
  have same := (compact_entries w k').2.1 _ _ _ _ kd kd'
  constructor
  · intro hit m pm
    obtain ⟨k,h,dk,mh⟩ := lower m pm (hit m pm)
    exact ⟨k,h,rpow_base w dk same,mh⟩
  intro high m pm
  obtain ⟨l,mm⟩ := total m m
  obtain ⟨k,h,dk,mh⟩ := high l (ro_rise w pm.1 pm mm)
  exact upper m l pm mm ⟨k,h,rpow_base w dk (am_rev same),mh⟩

#print axioms thermal_convergence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
