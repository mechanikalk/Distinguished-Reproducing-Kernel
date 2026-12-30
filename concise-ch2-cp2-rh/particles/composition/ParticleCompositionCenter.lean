import ParticleCompositionSelect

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

/-- Among all additive readings, one unit between the primitive
    positions and neutrality of the marked factor times the fixed
    quadratic recover the same two initial readings. -/
theorem particle_composition_center (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (gap : IntrinsicSum Q e n p) (balance : ∀ a b, (IntrinsicSum Q e b a ∧ ∃ c, IntrinsicSum Q b b c ∧ IntrinsicSum Q a c o) ↔
      SameRow Q a p ∧ SameRow Q b n)
    (rule : ProductReading Q e o K L Φ) :
    (Φ t e o ∧ ∀ a b, Φ e o a → Φ e e b → IntrinsicSum Q e a b) ↔ Φ e o n ∧ Φ e e p := by
  have dom := particle_line_domain w kc two three four
  have lo : Position Q e o K e o := (dom _ _).mpr (.inr (.inl ⟨am_refl,.inl am_refl⟩))
  have hi : Position Q e o K e e := (dom _ _).mpr (.inr (.inl ⟨am_refl,.inr am_refl⟩))
  have mid : Position Q e o K t e :=
    (dom _ _).mpr (.inr (.inr (.inr ⟨am_refl,.inr (.inl am_refl)⟩)))
  obtain ⟨x,_,F',G',A',_,_,_,U',_,_,_,_,_,_,hf,hg,ha,_,_,_,hu,_,_,ff,_,_,_,_,_,_,ga,_⟩ :=
    particle_line_ten w kc lp two three
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have lift : ∀ {a b c z}, Φ e o a → Φ e e b → IntrinsicSum Q a a c →
      IntrinsicSum Q b c z → Φ t e z := by
    intro a b c z fa gb aa bc
    have sq := rule.2.2 _ _ _ _ _ _ _ _ _ _ _ _ hf.1 hf.2.1 hf.1 hf.2.1 ha.1.1
      ⟨x,e,ha.2.2,am_one_live w⟩ ff two (zero o).1 fa fa aa
    exact rule.2.2 _ _ _ _ _ _ _ _ _ _ _ _ hg.1 hg.2.1 ha.1 ha.2.1 hu.1.1
      ⟨x,e,hu.2.2,am_one_live w⟩ ga (an_swap w three) (zero e).2 gb sq bc
  constructor
  · rintro ⟨neutral,step⟩
    obtain ⟨a,fa,_⟩ := rule.1 _ _ lo
    obtain ⟨b,gb,_⟩ := rule.1 _ _ hi
    have add := (an_group w).reversible.toProbeSum.total
    obtain ⟨c,aa⟩ := add a a
    obtain ⟨z,bc⟩ := add b c
    have zo := particle_composition_single rule mid (lift fa gb aa bc) neutral
    obtain ⟨bp,an'⟩ := (balance b a).mp
      ⟨step a b fa gb,c,aa,(ag_rows w am_refl am_refl zo).mp bc⟩
    exact ⟨rule.2.1 _ _ _ _ _ _ am_refl am_refl an' fa,
      rule.2.1 _ _ _ _ _ _ am_refl am_refl bp gb⟩
  rintro ⟨fn,gp⟩
  obtain ⟨_,c,nn,pc⟩ := (balance p n).mpr ⟨am_refl,am_refl⟩
  exact ⟨lift fn gp nn pc,fun _ _ fa gb => (ag_rows w am_refl
    (particle_composition_single rule lo fn fa) (particle_composition_single rule hi gp gb)).mp gap⟩

#print axioms particle_composition_center
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
