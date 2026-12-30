import ParticleSlotRealize
import ParticleFitSame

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

/-- A section in one order is determined on the whole carrier
    by its chart on the unit slice. The comparison includes points
    with blank first coordinate, with no division by that coordinate. -/
theorem particle_chart_complete (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) (sec : SectionSpan Q e o (fun _ => True) K F')
    (power : SectionPower Q e o F' j) :
    ∃ a b c d, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧
      SectionChart Q e o f F' a b c d ∧ ReportSlots Q e o r t j a b c d ∧
      ∀ G', SectionSpan Q e o (fun _ => True) K G' → SectionPower Q e o G' j →
        ∀ A B C D, SectionChart Q e o f G' A B C D →
          (Equivalent F' G' ↔ SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D) := by
  have close : ∀ {a b c d}, SectionChart Q e o f F' a b c d →
      (∀ G', SectionSpan Q e o (fun _ => True) K G' → SectionPower Q e o G' j →
        SectionChart Q e o f G' a b c d → Equivalent F' G') →
      ∀ G', SectionSpan Q e o (fun _ => True) K G' → SectionPower Q e o G' j →
        ∀ A B C D, SectionChart Q e o f G' A B C D →
          (Equivalent F' G' ↔ SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D) := by
    intro a b c d chart back G' gg other A B C D read
    refine ⟨fun same => particle_chart_unique w kc two three gg (particle_chart_equiv chart same) read,?_⟩
    rintro ⟨aa,bb,cc,dd⟩
    exact back G' gg other (particle_chart_rows w read ⟨am_rev aa,am_rev bb,am_rev cc,am_rev dd⟩)
  have blocks := particle_block_complete w kc two three sec
  have ro := am_null w
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · obtain ⟨a,ra,fixed⟩ := blocks.1 (particle_power_rows w power jo)
    have chart := particle_constant_chart w kc two three sec fixed
    refine ⟨a,o,o,o,ra,ro,ro,ro,chart,
      ((particle_slots w two three four).1 jo).mpr ⟨am_refl,am_refl,am_refl⟩,close chart ?_⟩
    intro G' gg other read
    obtain ⟨_,_,fixed'⟩ := (particle_block_complete w kc two three gg).1 (particle_power_rows w other jo)
    have eq := particle_chart_unique w kc two three gg read (particle_constant_chart w kc two three gg fixed')
    exact particle_constant_same w kc sec gg fixed fixed' eq.1
  · obtain ⟨a,b,ra,rb,fit⟩ := blocks.2.1 (particle_power_rows w power je)
    have chart := (particle_block_chart (c:=o) (d:=o) w).1 fit
    refine ⟨a,b,o,o,ra,rb,ro,ro,chart,
      ((particle_slots w two three four).2.1 je).mpr ⟨am_refl,am_refl⟩,close chart ?_⟩
    intro G' gg other read
    obtain ⟨_,_,_,_,fit'⟩ := (particle_block_complete w kc two three gg).2.1 (particle_power_rows w other je)
    have eq := particle_chart_unique w kc two three gg read ((particle_block_chart (c:=o) (d:=o) w).1 fit')
    exact particle_fit_same w kc two three _ (particle_block_one w).1 sec gg fit fit' eq
  · obtain ⟨a,b,c,ra,rb,rc,fit⟩ := blocks.2.2.1 (particle_power_rows w power jr)
    have chart := (particle_block_chart (d:=o) w).2.1 fit
    refine ⟨a,b,c,o,ra,rb,rc,ro,chart,
      ((particle_slots w two three four).2.2.1 jr).mpr am_refl,close chart ?_⟩
    intro G' gg other read
    obtain ⟨_,_,_,_,_,_,fit'⟩ := (particle_block_complete w kc two three gg).2.2.1 (particle_power_rows w other jr)
    have eq := particle_chart_unique w kc two three gg read ((particle_block_chart (d:=o) w).2.1 fit')
    exact particle_fit_same w kc two three _ (particle_block_two w two).1 sec gg fit fit' eq
  obtain ⟨a,b,c,d,ra,rb,rc,rd,fit⟩ := blocks.2.2.2 (particle_power_rows w power jt)
  have chart := (particle_block_chart w).2.2 fit
  refine ⟨a,b,c,d,ra,rb,rc,rd,chart,(particle_slots w two three four).2.2.2 jt,close chart ?_⟩
  intro G' gg other read
  obtain ⟨_,_,_,_,_,_,_,_,fit'⟩ := (particle_block_complete w kc two three gg).2.2.2 (particle_power_rows w other jt)
  have eq := particle_chart_unique w kc two three gg read ((particle_block_chart w).2.2 fit')
  exact particle_fit_same w kc two three _ (particle_block_three w two three).1 sec gg fit fit' eq

#print axioms particle_chart_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
