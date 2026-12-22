import ParticlePhaseGrade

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

/-- For a quarter turn the adjoint either retains or reverses
    the response. Both alternatives are detected by the order,
    independently of the choice between the two orientations. -/
theorem particle_grade_parity (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) : ∀ i j u, Turn Q e o i → SectionOrder Q e o K j → rpow_at Q e o i j u →
        (am_star Q e o u u ↔ SameRow Q j o ∨ SameRow Q j r) ∧
        ((∃ v, am_star Q e o u v ∧ IntrinsicSum Q u v o) ↔ SameRow Q j e ∨ SameRow Q j t) := by
  intro i j u hi order pow
  obtain ⟨g,p,eg,ip,star,zero,one,pair,cube,_,_,_,_,apart,_⟩ := particle_phase_values w two three hi
  have move : ∀ {m v}, SameRow Q j m → rpow_at Q e o i m v → SameRow Q u v :=
    fun {_ _} jm mv => rpow_congr w pow mv am_refl jm
  have skew : (SameRow Q j e ∨ SameRow Q j t) →
      (¬ am_star Q e o u u) ∧ ∃ v, am_star Q e o u v ∧ IntrinsicSum Q u v o := by
    rintro (je | jt)
    · have iu := am_rev (move je one)
      exact ⟨fun fixed => apart (am_star_congr w (am_star_move w fixed (am_rev iu) (am_rev iu)) star am_refl),
        p,am_star_move w star iu am_refl,(ag_rows w iu am_refl am_refl).mp ip⟩
    have pu := am_rev (move jt cube)
    exact ⟨fun fixed => apart (am_star_congr w (am_star_rev w star)
      (am_star_move w fixed (am_rev pu) (am_rev pu)) am_refl),
      i,am_star_move w (am_star_rev w star) pu am_refl,(ag_rows w pu am_refl am_refl).mp (an_swap w ip)⟩
  have even : (SameRow Q j o ∨ SameRow Q j r) → am_star Q e o u u ∧ ¬ SameRow Q u o := by
    rintro (jo | jr)
    · have ue := move jo zero
      exact ⟨am_star_move w am_star_one (am_rev ue) (am_rev ue),
        fun uo => am_one_live w (am_trans (am_rev ue) uo)⟩
    have ug := move jr pair
    exact ⟨am_star_move w (an_self w eg) (am_rev ug) (am_rev ug),
      fun uo => am_one_live w ((rc_add_zero w (am_trans (am_rev ug) uo)).mp eg)⟩
  have cases : (SameRow Q j o ∨ SameRow Q j r) ∨ (SameRow Q j e ∨ SameRow Q j t) := by
    rcases (particle_spectrum w kc two three).mp order with a|b|c|d
    · exact .inl (.inl a)
    · exact .inr (.inl b)
    · exact .inl (.inr c)
    exact .inr (.inr d)
  refine ⟨⟨fun fixed => cases.resolve_right (fun odd => (skew odd).1 fixed),fun h => (even h).1⟩,
    ?_,fun h => (skew h).2⟩
  rintro ⟨v,uv,sum⟩
  apply cases.resolve_left
  intro h
  have vu := am_star_congr w uv (even h).1 am_refl
  have twice := (ri_double w two).mpr ((ag_rows w am_refl vu am_refl).mp sum)
  exact (even h).2 (((am_zero w twice).mp am_refl).resolve_left (ri_two_live w two))

#print axioms particle_grade_parity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
