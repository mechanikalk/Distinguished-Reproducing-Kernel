import ParticleCenterReturn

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

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A value calculated from the frame occurs with its given name,
    because all representatives of each output row belong to the graph. -/
theorem particle_coupling_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    {T : X → X → X → X → X → Prop}
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (fit : PlaneFit Q e o F' T i j k l) (point : T x a b c d)
    (value : Blend Q e o a b c d i j k l z) : F' x z := by
  obtain ⟨_,fx,read⟩ := fit x a b c d point
  exact particle_section_rows w kc sec fx (particle_blend_same w read value)

/-- The values on the two frame elements can vary independently.
    Their rows determine the entire first-order section. -/
theorem particle_coupling_two (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∀ a b, Aligned Q e a → Aligned Q e b →
      ∃ F', PowerSpace Q e o K e F' ∧ F' e a ∧ F' f b ∧
        ∀ G', PowerSpace Q e o K e G' → G' e a → G' f b → Equivalent F' G' := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have left : BlockOne Q e o f e e o o o :=
    ⟨⟨am_unit,am_null w,o,am_zero_left,(zero e).2⟩,am_refl,am_refl⟩
  have right : BlockOne Q e o f f o e o o :=
    ⟨⟨am_null w,am_unit,f,am_one_left,(zero f).1⟩,am_refl,am_refl⟩
  have ends : ∀ {H' : X → X → Prop} {i j}, SectionSpan Q e o (fun _ => True) K H' →
      PlaneFit Q e o H' (BlockOne Q e o f) i j o o → H' e i ∧ H' f j := by
    intro H' i j sec fit
    exact ⟨particle_coupling_read w kc sec fit left
      ⟨i,o,o,o,i,o,am_one_left,am_zero_left,am_zero_left,am_zero_left,(zero i).2,(zero o).1,(zero i).2⟩,
      particle_coupling_read w kc sec fit right
      ⟨o,j,o,o,o,j,am_zero_left,am_one_left,am_zero_left,am_zero_left,(zero o).1,(zero j).2,(zero j).1⟩⟩
  intro a b ra rb
  obtain ⟨F',sf,pf,fit⟩ := (particle_block_realize w kc two three).1 a b ra rb
  obtain ⟨fe,ff⟩ := ends sf fit
  refine ⟨F',⟨sf,pf⟩,fe,ff,?_⟩
  intro G' pg ge gf
  obtain ⟨_,_,_,_,other⟩ := (particle_block_complete w kc two three pg.1).2.1 pg.2
  obtain ⟨gi,gj⟩ := ends pg.1 other
  exact particle_fit_same w kc two three _ (particle_block_one w).1 sf pg.1 fit other
    ⟨particle_section_single w kc two three pg.1 ge gi,
      particle_section_single w kc two three pg.1 gf gj,am_refl,am_refl⟩

/-- The two frame elements read the pure quadratic coefficients.
    At their sum both primitive readings are one. Subtracting the
    two pure contributions determines the mixed coefficient, with
    every triple of aligned readings attained. -/
theorem particle_coupling_three (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∃ x, IntrinsicSum Q e f x ∧ ap_value Q e o x e e ∧ ap_value Q e o x f e ∧
      ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        ∃ F', PowerSpace Q e o K r F' ∧ F' e a ∧ F' f b ∧ F' x c ∧
          ∀ G', PowerSpace Q e o K r G' → G' e a → G' f b → G' x c → Equivalent F' G' := by
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨x,ef⟩ := add e f
  obtain ⟨xe,xf⟩ := ap_coordinates w ef am_one_left am_unit
  have left : BlockTwo Q e o f e e o o o :=
    ⟨e,o,e,o,o,o,⟨am_unit,am_null w,o,am_zero_left,(zero e).2⟩,
      ⟨am_one_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left⟩,am_refl⟩
  have right : BlockTwo Q e o f f o o e o :=
    ⟨o,e,o,o,o,e,⟨am_null w,am_unit,f,am_one_left,(zero f).1⟩,
      ⟨am_zero_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left⟩,am_refl⟩
  have both : BlockTwo Q e o f x e e e o :=
    ⟨e,e,e,e,e,e,⟨am_unit,am_unit,f,am_one_left,ef⟩,
      ⟨am_one_left,am_one_left,am_one_left,am_one_left,am_one_left,am_one_left,am_one_left⟩,am_refl⟩
  have readings : ∀ {H' : X → X → Prop} {i j k}, SectionSpan Q e o (fun _ => True) K H' →
      PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      H' e i ∧ H' f k ∧ ∀ {u v}, IntrinsicSum Q i k u → IntrinsicSum Q u j v → H' x v := by
    intro H' i j k sec fit
    refine ⟨particle_coupling_read w kc sec fit left
      ⟨i,o,o,o,i,o,am_one_left,am_zero_left,am_zero_left,am_zero_left,(zero i).2,(zero o).1,(zero i).2⟩,
      particle_coupling_read w kc sec fit right
      ⟨o,o,k,o,k,o,am_zero_left,am_zero_left,am_one_left,am_zero_left,(zero k).1,(zero o).1,(zero k).2⟩,?_⟩
    intro u v ik uj
    exact particle_coupling_read w kc sec fit both
      ⟨i,j,k,o,u,j,am_one_left,am_one_left,am_one_left,am_zero_left,ik,(zero j).2,uj⟩
  refine ⟨x,ef,xe,xf,?_⟩
  intro a b c ra rb rc
  obtain ⟨u,ab⟩ := add a b
  obtain ⟨j,uj⟩ := law.reversible.onto u c
  have rj := az_diff_axis w (an_sum_axis w ra rb ab) rc uj
  obtain ⟨F',sf,pf,fit⟩ := (particle_block_realize w kc two three).2.1 a j b ra rj rb
  obtain ⟨fe,ff,fx⟩ := readings sf fit
  refine ⟨F',⟨sf,pf⟩,fe,ff,fx ab uj,?_⟩
  intro G' pg ge gf gx
  obtain ⟨_,l,_,_,_,_,other⟩ := (particle_block_complete w kc two three pg.1).2.2.1 pg.2
  obtain ⟨gi,gk,read⟩ := readings pg.1 other
  have ai := particle_section_single w kc two three pg.1 ge gi
  have bk := particle_section_single w kc two three pg.1 gf gk
  obtain ⟨_,ul⟩ := add u l
  have cv := particle_section_single w kc two three pg.1 gx (read ((ag_rows w ai bk am_refl).mp ab) ul)
  exact particle_fit_same w kc two three _ (particle_block_two w two).1 sf pg.1 fit other
    ⟨ai,law.cancel uj ul cv,bk,am_refl⟩

#print axioms particle_coupling_read
#print axioms particle_coupling_two
#print axioms particle_coupling_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
