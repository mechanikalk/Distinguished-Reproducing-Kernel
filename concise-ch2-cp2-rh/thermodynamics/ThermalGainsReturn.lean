import ThermalEnergyGain
import ThermalColdCofinal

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

/-- The raw contact energy detects cold suppression at each point
    by its quadrance. Passing every positive scalar gain, even once
    each, is equivalent to passing them each eventually and to
    cofinality of the recovered counts. -/
theorem thermal_gains_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s k, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      let energy := ContactEnergyAt Q e o K L r s k
      let cofinal := ∀ g, ro_positive Q e o g → ∃ n, rc_count Q e o n ∧ ro_less Q e o g n
      let passed := fun g => ∃ i C y, energy i C ∧ am_mul Q e o g C y ∧ ro_less Q e o y e
      let settled := fun g => ∃ n, rc_count Q e o n ∧ (¬ SameRow Q n o) ∧
        ∀ i, rc_count Q e o i → RadialLe Q e o n i →
          ∀ C, energy i C → ∃ y, am_mul Q e o g C y ∧ ro_less Q e o y e
      (∀ i, rc_count Q e o i → ¬ SameRow Q i o → ∃ C, energy i C) ∧
      (∀ i j C B, energy i C → energy j B → SameRow Q i j → SameRow Q C B) ∧
      (∀ i C, energy i C → rc_count Q e o i ∧ (¬ SameRow Q i o) ∧ ro_positive Q e o C) ∧
      (∀ g, ro_positive Q e o g →
        let covered := ∃ n, rc_count Q e o n ∧ ro_less Q e o g n
        (covered ↔ passed g) ∧ (covered ↔ settled g)) ∧
      (∀ x, ∃ q v, hs_read Q e o true e x e o q v) ∧
      (∀ x q v, hs_read Q e o true e x e o q v →
        (ColdVanishes Q e o K x ↔ ∃ i C, energy i C ∧ ro_less Q e o C q) ∧
        (ColdVanishes Q e o K x ↔ ∃ n, rc_count Q e o n ∧ (¬ SameRow Q n o) ∧
          ∀ i, rc_count Q e o i → RadialLe Q e o n i →
            ∀ C, energy i C → ro_less Q e o C q)) ∧
      ((∀ x, ¬ SameRow Q x o → ColdVanishes Q e o K x) ↔ cofinal) ∧
      (cofinal ↔ ∀ g, ro_positive Q e o g → passed g) ∧
      (cofinal ↔ ∀ g, ro_positive Q e o g → settled g) ∧
      rc_count Q e o e ∧ ro_positive Q e o e ∧ rc_count Q e o r ∧ ro_less Q e o e r ∧
      (¬ ColdVanishes Q e o K o) ∧ ColdVanishes Q e o K e
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,s,_,_,_,_,_,u,G₁,G₂,two,three,_,_,_,_,_,_,_,_,_,eu,sg,rw,_⟩ :=
    thermal_raw_pair w kc lp
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  have existsAt := fun i => thermal_contact_energy_exists (i:=i) w ee kc lp two three five
  have data := fun i C => thermal_energy_stage (i:=i) (C:=C) w ee kc lp two three five eu sg rw
  have gains := fun g => thermal_energy_gain (g:=g) w existsAt data
  obtain ⟨survive,gone,_⟩ := thermal_survival w kc
  have cold := gone o e ((kc o o e).mpr (ac_unit w (ap_zero w o)).1)
  refine ⟨r,s,k,two,three,five,existsAt,fun _ _ _ _ => thermal_contact_energy_same w ee kc lp two three,
    ?_,gains,fun x => radial_exists (x:=x) (sign:=true) w
      (fun hit => (compact_positive w hit).2 am_refl),
    ?_,thermal_cold_cofinal w kc two,
    ⟨fun co g pg => (gains g pg).1.mp (co g pg),fun pass g pg => (gains g pg).1.mpr (pass g pg)⟩,
    ⟨fun co g pg => (gains g pg).2.mp (co g pg),fun pass g pg => (gains g pg).2.mpr (pass g pg)⟩,
    count_one w,ro_unit w,rc_succ (count_one w) two,roc_next w two,survive,cold⟩
  · intro i C read
    obtain ⟨ci,ni,pc,_⟩ := data i C read
    exact ⟨ci,ni,pc⟩
  intro x q v read
  obtain ⟨m,xx,_⟩ := ap_total w x x
  obtain ⟨h,em⟩ := (an_group w).reversible.toProbeSum.total e m
  have cell : RadialCell Q e o h q m :=
    ⟨x,v,(shell_equations (m:=o) w xx).1.mpr em,xx,read⟩
  have count := thermal_cold_count w kc two read
  obtain ⟨someStage,allLater⟩ := thermal_energy_threshold w existsAt data (thermal_cell_read w cell).2.1
  exact ⟨count.trans someStage,count.trans allLater⟩

#print axioms thermal_gains_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
