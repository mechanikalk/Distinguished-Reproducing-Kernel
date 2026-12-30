import ParticleTogetherTest

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A live table with blank diagonal uses both rows. Test each
    quadratic against zero constructively, then appeal to diagonal
    uniqueness in the family with the other row absent. -/
theorem particle_together_rows (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pa : PowerSpace Q e o K r A') (ax : A' x e)
    (c : Coupling Q e o t K Φ) (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) (blank : ∀ x, Φ x x o) :
    (∃ y a, Φ e y a ∧ ¬ SameRow Q a o) ∧ (∃ y b, Φ f y b ∧ ¬ SameRow Q b o) := by
  have space := particle_power_space w kc lp r
  have order : SectionOrder Q e o K r := ⟨A',pa.1,⟨x,e,ax,am_one_live w⟩,pa.2⟩
  obtain ⟨H',_,ph,zero⟩ := particle_space_blank w kc two three space pa (rc_succ (count_one w) two)
  let Ψ := CrossEvaluation Q e o F' G' H' H'
  have empty : ∀ x y, Ψ x y o := by
    intro x y
    obtain ⟨a,xa,_⟩ := ap_total w x e
    obtain ⟨b,xb,_⟩ := ap_total w x f
    have fa := (first x a).mpr xa
    have gb := (second x b).mpr xb
    have pf := (particle_primitive_label w kc two three).mpr ⟨e,first⟩
    have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
    exact ⟨a,b,fa,gb,o,o,⟨o,zero y,am_zero_right w (particle_section_aligned w kc pf.1 fa)⟩,
      ⟨o,zero y,am_zero_right w (particle_section_aligned w kc pg.1 gb)⟩,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1⟩
  have d : Coupling Q e o t K Ψ := (particle_coupling_realize w kc lp two three select first second ph ph).1
  have diag : ∀ x z, Φ x x z ↔ Ψ x x z := by
    intro x z
    exact ⟨fun hit => particle_section_rows w kc (d.2.1 x) (empty x x)
        (particle_section_single w kc two three (c.2.1 x) (blank x) hit),
      fun hit => particle_section_rows w kc (c.2.1 x) (blank x)
        (particle_section_single w kc two three (d.2.1 x) (empty x x) hit)⟩
  have only := particle_probe_diagonal w kc lp two three four select first second c d diag
  have fail (eq : ∀ x, Equivalent (Φ x) (Ψ x)) : False := by
    obtain ⟨u,v,b,hit,nz⟩ := live
    exact nz (particle_section_single w kc two three (d.2.1 u) ((eq u v b).mp hit) (empty u v))
  have check := ((select Φ).mp c).2
  constructor
  · rcases particle_space_test w kc two three four order (check e) ph zero with yes|no
    · exact yes
    exact False.elim (fail (only (.inr ⟨fun y => (no y o).mpr (zero y),empty e⟩)))
  rcases particle_space_test w kc two three four order (check f) ph zero with yes|no
  · exact yes
  exact False.elim (fail (only (.inl ⟨fun y => (no y o).mpr (zero y),empty f⟩)))

#print axioms particle_together_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
