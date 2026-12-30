import ParticlePartnerReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P F' : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d j k r t : X}

/-- A live coefficient detects a live value on the actual section.
    Conversely a blank chart forces the entire section to be blank,
    including away from the slice where the chart was read. -/
theorem particle_line_live (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) (sf : PowerSpace Q e o K j F')
    (chart : SectionChart Q e o f F' a b c d) :
    (∃ x z, F' x z ∧ ¬ SameRow Q z o) ↔
      (¬ SameRow Q a o) ∨ (¬ SameRow Q b o) ∨ (¬ SameRow Q c o) ∨ ¬ SameRow Q d o := by
  have cj := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨G',_,sg,blank⟩ := particle_space_blank w kc two three (particle_power_space w kc lp j) sf cj
  have flat : SectionChart Q e o f G' o o o o := particle_flat_chart w (fun _ x _ => blank x)
  constructor
  · rintro ⟨x,z,hit,nz⟩
    rcases ro_cases w a with ao|na
    · rcases ro_cases w b with bo|nb
      · rcases ro_cases w c with co|nc
        · refine .inr (.inr (.inr ?_))
          intro do'
          obtain ⟨_,_,_,_,_,_,_,_,known,_,test⟩ :=
            particle_chart_complete w kc two three four order sg.1 sg.2
          have rows := particle_chart_unique w kc two three sg.1 known flat
          have zero := particle_chart_rows w chart ⟨ao,bo,co,do'⟩
          have same := (test F' sf.1 sf.2 o o o o zero).mpr rows
          exact nz (particle_section_single w kc two three sf.1 hit ((same x o).mp (blank x)))
        exact .inr (.inr (.inl nc))
      exact .inr (.inl nb)
    exact .inl na
  intro live
  rcases particle_space_test w kc two three four order sf sg blank with hit|same
  · exact hit
  obtain ⟨ao,bo,co,do'⟩ := particle_chart_unique w kc two three sg.1 (particle_chart_equiv chart same) flat
  rcases live with na|nb|nc|nd
  · exact False.elim (na ao)
  · exact False.elim (nb bo)
  · exact False.elim (nc co)
  exact False.elim (nd do')

#print axioms particle_line_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
