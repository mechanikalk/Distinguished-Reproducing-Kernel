import ParticleTogetherCompare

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

/-- Both first-slot values survive the first simultaneous test
    on tables with exactly the same nonzero diagonal. -/
theorem particle_together_witness (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (fx : F' x e) (gx : G' x e)
    (once : ∀ Φ, Coupling Q e o t K Φ →
      (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o)) :
    let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    let probe := measure F' R' S'
    let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
    (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
      Coupling Q e o t K (OuterReading Q e o F' H') ∧ live (OuterReading Q e o F' H') ∧
      Coupling Q e o t K (OuterReading Q e o G' H') ∧ live (OuterReading Q e o G' H') ∧
      (∀ q, probe (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
      (∀ q, probe (OuterReading Q e o G' H') q ↔ SameRow Q q p)) →
    ∃ Φ Ψ, Coupling Q e o t K Φ ∧ Coupling Q e o t K Ψ ∧ live Φ ∧ live Ψ ∧
      (∀ x z, Φ x x z ↔ Ψ x x z) ∧ Φ x x e ∧ Ψ x x e ∧
      probe Φ l ∧ probe Ψ p ∧ CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e := by
  intro measure probe live outer
  have ax := particle_line_unit_product w kc two three pa.1 ff fx fx
  have bx := particle_line_unit_product w kc two three pb.1 fg fx gx
  obtain ⟨c,lc,_,_,low,_⟩ := outer B' pb ⟨x,e,bx,am_one_live w⟩
  obtain ⟨_,_,d,ld,_,high⟩ := outer A' pa ⟨x,e,ax,am_one_live w⟩
  obtain ⟨same,ce,de,_⟩ := particle_probe_collision w kc two three first second pf pg pa pb ff fg fx gx
  have basis := particle_primitive_basis w
  have fe := (first e e).mpr basis.2.1
  have fo := (first f o).mpr (ap_swap w basis.2.2.2 am_star_zero)
  have go := (second e o).mpr basis.2.2.2
  obtain ⟨u,eu⟩ := (particle_span w kc two three pb.1 e).1
  obtain ⟨v,fv⟩ := (particle_span w kc two three pb.1 f).1
  have zero := particle_section_rows w kc pb.1 eu ((am_zero w (fg e e o u fe go eu)).mpr (.inr am_refl))
  have left : OuterReading Q e o F' B' e e o := ⟨e,o,fe,zero,am_one_left⟩
  have right : OuterReading Q e o F' B' f f o := ⟨o,v,fo,fv,am_zero_left⟩
  exact ⟨_,_,c,d,lc,ld,same,ce,de,(low l).mpr am_refl,(high p).mpr am_refl,
    (once _ c).mpr ⟨left,right⟩,(once _ d).mpr ⟨(same e o).mp left,(same f o).mp right⟩⟩

#print axioms particle_together_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
