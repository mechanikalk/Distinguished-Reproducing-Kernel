import ParticleCompositionReturn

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

/-- Squaring the two complementary phases produces exactly the two
    nonidentity cube roots of the unit. Negating a candidate turns the
    cube test into the previously classified negative-unit test. -/
theorem particle_center_roots (w : rw_marked Q e o f M D₀ P)
    (ph : SixthPair Q e o a b) (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n) :
    ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
      am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
      ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n := by
  have opp := (an_group w).reversible.onto
  obtain ⟨g,neg⟩ := opp e o
  have rev := sixth_reverse w ph
  obtain ⟨_,bm',aa',_⟩ := particle_trace_phase w ph neg
  obtain ⟨_,an',bb',_⟩ := particle_trace_phase w rev neg
  have bm := (ag_rows w am_refl (am_congr w aa' aa am_refl am_refl) am_refl).mp bm'
  have an := (ag_rows w am_refl (am_congr w bb' bb am_refl am_refl) am_refl).mp an'
  have diff := (particle_factor_six w ph).2.2.2.1
  have na : ¬ SameRow Q a o := fun z => am_one_live w ((am_zero w ph.2.2).mpr (.inl z))
  have nb : ¬ SameRow Q b o := fun z => am_one_live w ((am_zero w rev.2.2).mpr (.inl z))
  have gg := sign_unit w neg
  have gm := sign_mul w neg bm
  have gn := sign_mul w neg an
  have mm := aq_quad w gg bb gm gm am_one_left
  have nn := aq_quad w gg aa gn gn am_one_left
  have mn := aq_quad w ph.2.2 ph.2.2 aa bb am_one_left
  refine ⟨fun me => diff ((am_cancel w na aa ph.2.2).mpr me),
    fun ne => diff (am_rev ((am_cancel w nb bb rev.2.2).mpr ne)),?_,mm,nn,mn,?_⟩
  · intro same
    have bn := (ag_rows w am_refl same am_refl).mp bm
    exact diff (an_unique w (an_swap w an) (an_swap w bn))
  intro s
  constructor
  · intro cube
    obtain ⟨y,sy⟩ := opp s o
    have ge := am_one_right w (ad_axis w gg)
    have yg := hs_cube_product w ⟨e,gg,ge⟩ cube (sign_mul w neg sy) ge
    rcases sixth_odd w ph neg yg with same|same|same
    · exact .inl (an_unique w (an_swap w ((ag_rows w am_refl same am_refl).mp sy)) (an_swap w neg))
    · exact .inr (.inr (an_unique w (an_swap w ((ag_rows w am_refl same am_refl).mp sy)) an))
    exact .inr (.inl (an_unique w (an_swap w ((ag_rows w am_refl same am_refl).mp sy)) bm))
  rintro (se|sm|sn)
  · exact ⟨e,am_move w am_one_left (am_rev se) (am_rev se) am_refl,
      am_move w am_one_left (am_rev se) am_refl am_refl⟩
  · exact ⟨n,am_move w mm (am_rev sm) (am_rev sm) am_refl,am_move w mn (am_rev sm) am_refl am_refl⟩
  exact ⟨m,am_move w nn (am_rev sn) (am_rev sn) am_refl,
    am_move w (am_reverse w mn) (am_rev sn) am_refl am_refl⟩

#print axioms particle_center_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
