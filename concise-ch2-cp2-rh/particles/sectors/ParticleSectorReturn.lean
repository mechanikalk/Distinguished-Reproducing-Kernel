import ParticleFourAtoms
import ParticleSectorInclusion
import ParticleSectorModes

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- From the original comparison datum recover the minimal
    shared invariant subspaces and compare their measured ranks
    and response profiles at the same unit. -/
theorem particle_sector_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ f r t k U, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      am_mul Q e o r t U ∧
      TransferTest Q e o K r t t r e ∧ ReportRates Q e o K r t U t U k k t ∧
      (SharedAtom Q e o K L (PowerSpace Q e o K o) ∧
        SharedAtom Q e o K L (PowerSpace Q e o K e) ∧
        SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
        SharedAtom Q e o K L (PowerSpace Q e o K t) ∧
        (¬ ∀ F', PowerSpace Q e o K o F' ↔ PowerSpace Q e o K e F') ∧
        (¬ ∀ F', PowerSpace Q e o K o F' ↔ PowerSpace Q e o K r F') ∧
        (¬ ∀ F', PowerSpace Q e o K o F' ↔ PowerSpace Q e o K t F') ∧
        (¬ ∀ F', PowerSpace Q e o K e F' ↔ PowerSpace Q e o K r F') ∧
        (¬ ∀ F', PowerSpace Q e o K e F' ↔ PowerSpace Q e o K t F') ∧
        (¬ ∀ F', PowerSpace Q e o K r F' ↔ PowerSpace Q e o K t F') ∧
        ∀ 𝒮, SharedAtom Q e o K L 𝒮 →
          (∀ F', 𝒮 F' ↔ PowerSpace Q e o K o F') ∨
          (∀ F', 𝒮 F' ↔ PowerSpace Q e o K e F') ∨
          (∀ F', 𝒮 F' ↔ PowerSpace Q e o K r F') ∨
          (∀ F', 𝒮 F' ↔ PowerSpace Q e o K t F')) ∧
      (∀ 𝒮, SharedAtom Q e o K L 𝒮 ↔
          ∃ j, SectionOrder Q e o K j ∧ ∀ F', 𝒮 F' ↔ PowerSpace Q e o K j F') ∧
      (∀ 𝒮 F' j x z, SharedSpace Q e o K L 𝒮 → 𝒮 F' → SectionPower Q e o F' j →
        F' x z → (¬ SameRow Q z o) → ∀ G', PowerSpace Q e o K j G' → 𝒮 G') ∧
      (∀ j n F' x z, PowerSpace Q e o K j F' → PowerSpace Q e o K n F' →
        F' x z → (¬ SameRow Q z o) → SameRow Q j n) ∧
      (∀ 𝒮 𝒯, SharedSpace Q e o K L 𝒮 → SharedSpace Q e o K L 𝒯 → (∃ F', 𝒯 F') →
        ((∀ F', 𝒮 F' → 𝒯 F') ↔
          ∀ 𝒜, SharedAtom Q e o K L 𝒜 → (∀ F', 𝒜 F' → 𝒮 F') → ∀ F', 𝒜 F' → 𝒯 F')) ∧
      (∀ 𝒮, SharedAtom Q e o K L 𝒮 →
        ∃ j m c l I J N W, SectionOrder Q e o K j ∧
          (∀ F', 𝒮 F' ↔ PowerSpace Q e o K j F') ∧
          IntrinsicSum Q j e m ∧ am_mul Q e o m m c ∧ IntrinsicSum Q l e c ∧
          ZLabel Q e o j l ∧ SameRow Q I e ∧ ExchangeMode Q e o K U t U k k t l I J N W ∧
          (∀ a b, SectorCensus Q e o 𝒮 a b ↔ SameRow Q a m ∧ SameRow Q b c) ∧
          ∀ a b c d, (∃ F', 𝒮 F' ∧ SectionChart Q e o f F' a b c d) ↔
            Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧ ReportSlots Q e o r t j a b c d) ∧
      (∀ l, (∃ I J N W, SameRow Q I e ∧ ExchangeMode Q e o K U t U k k t l I J N W) ↔
          ∃ 𝒮 a b, SharedAtom Q e o K L 𝒮 ∧ SectorCensus Q e o 𝒮 a b ∧ IntrinsicSum Q l e b) ∧
      (∀ 𝒮 𝒯 a b c d, SharedAtom Q e o K L 𝒮 → SharedAtom Q e o K L 𝒯 →
          SectorCensus Q e o 𝒮 a b → SectorCensus Q e o 𝒯 c d →
          ((∀ F', 𝒮 F' ↔ 𝒯 F') ↔ SameRow Q a c) ∧ (SameRow Q a c ↔ SameRow Q b d)) ∧
      ∀ 𝒮 𝒯 a b c d l z I J N W A B C D, SharedAtom Q e o K L 𝒮 → SharedAtom Q e o K L 𝒯 →
          SectorCensus Q e o 𝒮 a b → SectorCensus Q e o 𝒯 c d →
          IntrinsicSum Q l e b → IntrinsicSum Q z e d → SameRow Q I e → SameRow Q A e →
          ExchangeMode Q e o K U t U k k t l I J N W → ExchangeMode Q e o K U t U k k t z A B C D →
          ((∀ F', 𝒮 F' ↔ 𝒯 F') ↔ SameRow Q J B) ∧ (SameRow Q J B → SameRow Q N C ∧ SameRow Q W D)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  have ct := rc_succ (rc_succ (count_one w) two) three
  have nt := roc_live w (rc_succ (count_one w) two) three
  obtain ⟨h,_,_,_,third,_⟩ := am_inverse w (am_star_axis w (rc_self w ct)) nt
  obtain ⟨p,twice⟩ := add h h
  obtain ⟨g,neg,_⟩ := (an_group w).inverse e
  obtain ⟨U,rt,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) t
  exact ⟨_,r,t,k,U,two,three,four,rt,
    (particle_transfer_test w kc lp two three).mpr ⟨am_refl,am_refl,am_refl⟩,
    (particle_report_rates w kc lp two three four rt).mpr ⟨am_refl,am_refl,am_refl,am_refl,am_refl,am_refl⟩,
    particle_four_atoms w kc lp two three four,
    fun _ => particle_atoms w kc lp two three four,
    fun _ _ _ _ _ space mem power hit nz _ => particle_generate w kc lp two three four space mem power hit nz,
    fun _ _ _ _ _ => particle_order_separate w kc two three,
    fun _ _ => particle_sector_inclusion w kc lp two three four,
    fun _ => particle_sector_census w kc lp two three four third twice neg rt,
    particle_sector_modes w kc lp two three four third twice neg rt,
    particle_sector_distinct w kc lp two three four third twice neg rt,
    particle_sector_profiles w kc lp two three four third twice neg rt⟩

#print axioms particle_sector_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
