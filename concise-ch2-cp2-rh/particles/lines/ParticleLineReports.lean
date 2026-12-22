import ParticleLineDetect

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
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- An attained exponent on a live section is a thermal report.
    Conversely every count report produces such a section. -/
theorem particle_line_reports (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) (n : X) :
    (rc_count Q e o n ∧ ShellProjection Q e o j n ↔
      SectionOrder Q e o K n ∧ ∃ F', PowerSpace Q e o K j F' ∧
        (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧ AxisWeight Q e o K L n F') := by
  have cj := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨h,ej⟩ := (an_group w).reversible.toProbeSum.total e j
  have move : ∀ {u v}, rc_count Q e o u → ShellProjection Q e o j u → SameRow Q u v →
      ShellProjection Q e o j v := by
    intro u v cu rep uv
    have lt := (thermal_projection_count w cj cu ej).1.mp rep
    exact (thermal_projection_count w cj (count_move w cu uv) ej).1.mpr
      (ro_lt_rows w lt uv am_refl)
  constructor
  · rintro ⟨cn,rep⟩
    have cases := particle_slot_index w kc two three four order cn rep
    have index := (particle_spectrum w kc two three).mpr cases
    refine ⟨index,?_⟩
    have build : ∀ a b c d, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
        ReportSlots Q e o r t j a b c d →
        ((¬ SameRow Q a o) ∨ (¬ SameRow Q b o) ∨ (¬ SameRow Q c o) ∨ ¬ SameRow Q d o) →
        ((¬ SameRow Q a o → SameRow Q o n) ∧
          (¬ SameRow Q b o → SameRow Q e n) ∧
          (¬ SameRow Q c o → SameRow Q r n) ∧
          (¬ SameRow Q d o → SameRow Q t n)) →
        ∃ F', PowerSpace Q e o K j F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
          AxisWeight Q e o K L n F' := by
      intro a b c d ra rb rc rd slots live single
      obtain ⟨F',sec,power,chart⟩ :=
        (particle_slot_iff w kc two three four order).mpr ⟨ra,rb,rc,rd,slots⟩
      have sf : PowerSpace Q e o K j F' := ⟨sec,power⟩
      exact ⟨F',sf,(particle_line_live w kc lp two three four order sf chart).mpr live,
        (particle_line_support w kc lp two three four order sf chart index).mpr single⟩
    have zero := am_null w
    have ne := am_one_live w
    rcases cases with eq|eq|eq|eq
    · exact build e o o o am_unit zero zero zero
        ⟨fun _ => move cn rep eq,fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun no => (no am_refl).elim⟩
        (.inl ne)
        ⟨fun _ => am_rev eq,fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun no => (no am_refl).elim⟩
    · exact build o e o o zero am_unit zero zero
        ⟨fun no => (no am_refl).elim,fun _ => move cn rep eq,fun no => (no am_refl).elim,fun no => (no am_refl).elim⟩
        (.inr (.inl ne))
        ⟨fun no => (no am_refl).elim,fun _ => am_rev eq,fun no => (no am_refl).elim,fun no => (no am_refl).elim⟩
    · exact build o o e o zero zero am_unit zero
        ⟨fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun _ => move cn rep eq,fun no => (no am_refl).elim⟩
        (.inr (.inr (.inl ne)))
        ⟨fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun _ => am_rev eq,fun no => (no am_refl).elim⟩
    · exact build o o o e zero zero zero am_unit
        ⟨fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun _ => move cn rep eq⟩
        (.inr (.inr (.inr ne)))
        ⟨fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun _ => am_rev eq⟩
  rintro ⟨index,F',sf,live,weight⟩
  have line : UnitLine Q e o K L F' := by
    intro R' kr lr fix
    obtain ⟨s,_,phase,_⟩ := particle_line_phase w kc lp kr fix
    obtain ⟨u,_,gain⟩ := weight R' kr lr fix s phase
    exact ⟨u,gain⟩
  obtain ⟨m,cm,rep,other⟩ := (particle_line_equiv w kc lp two three four order sf live).1.mp line
  have im := (particle_spectrum w kc two three).mpr (particle_slot_index w kc two three four order cm rep)
  have mn := particle_line_unique w kc lp two three four order sf live im index other weight
  exact ⟨count_move w cm mn,move cm rep mn⟩

#print axioms particle_line_reports
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
