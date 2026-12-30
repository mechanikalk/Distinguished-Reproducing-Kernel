import ParticleLineComplement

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

/-- The first reading is against the admitted unit. The second
    completes it to a full comparison. Their weights follow from
    preservation of the first label and the complementary action. -/
theorem particle_line_basis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∃ x F' G', PairResolution Q e o F' G' ∧
      (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      F' x e ∧ G' x e ∧ PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧
      PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' := by
  let F' := fun x a => ap_value Q e o x e a
  let G' := fun x a => ap_value Q e o x f a
  have first : ∀ y a, F' y a ↔ ap_value Q e o y e a := fun _ _ => Iff.rfl
  have second : ∀ y a, G' y a ↔ ap_value Q e o y f a := fun _ _ => Iff.rfl
  have sf := (particle_primitive_label w kc two three).mpr ⟨e,first⟩
  have sg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
  have pair := (particle_resolution_labels w kc lp).mpr ⟨e,f,particle_primitive_basis w,first,second⟩
  obtain ⟨_,_,R',rev,cells,fg⟩ := (particle_partner_resolution w kc lp).mp pair
  obtain ⟨x,_,_,_,bf,ax⟩ := particle_frame_make w am_unit am_unit
  obtain ⟨fx,gx⟩ := ap_coordinates w ax bf am_unit
  have base : AxisWeight Q e o K L o F' := by
    intro B' kr lr fix s phase
    obtain ⟨⟨_,_,unit⟩,_⟩ := (particle_line_axis w kc lp kr fix s).mp phase
    refine ⟨e,rpow_zero (ad_axis w unit),?_⟩
    intro y z a b yz fa fb
    have keep := (hs_action_linear w kc lp kr).1 yz fix ((first y a).mp fa)
    exact am_move w am_one_left am_refl am_refl (ap_unique w keep ((first z b).mp fb))
  have zero : SectionOrder Q e o K o := (particle_spectrum w kc two three).mpr (.inl am_refl)
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  exact ⟨x,F',G',pair,first,second,fx,gx,sf,base,sg,
    particle_line_complement w kc lp two three sf sg rev cells fg base zero (count_one w) oe⟩

theorem particle_line_constant (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∃ H', PowerSpace Q e o K o H' ∧ AxisWeight Q e o K L o H' ∧ ∀ x, H' x e := by
  let H' := fun x z => K x o z
  have sec : SectionSpan Q e o (fun _ => True) K H' := particle_column Q e o K o
  have hit : ∀ x, H' x e := fun x => (kc _ _ _).mpr (ac_unit w (ap_null w (ra_origin w) x)).1
  have same : ∀ x z, H' x z → SameRow Q e z :=
    fun x _ hz => particle_section_single w kc two three sec (hit x) hz
  refine ⟨H',⟨sec,?_⟩,?_,hit⟩
  · intro s x y z sx hz
    exact ⟨e,e,rpow_zero (ad_axis w sx),am_move w am_one_left am_refl (same x z hz) am_refl,hit y⟩
  intro R' kr lr fix s phase
  obtain ⟨⟨_,_,unit⟩,_⟩ := (particle_line_axis w kc lp kr fix s).mp phase
  exact ⟨e,rpow_zero (ad_axis w unit),fun x y a b _ xa yb =>
    am_move w am_one_left am_refl (same x a xa) (same y b yb)⟩

#print axioms particle_line_basis
#print axioms particle_line_constant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
