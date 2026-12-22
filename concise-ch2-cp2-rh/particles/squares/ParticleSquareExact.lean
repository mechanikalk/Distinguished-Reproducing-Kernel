import ParticleSquareLinear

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

/-- The centered sections which still have their pointwise square
    in the compact span are exactly the first-order sections.
    There is no liveness, order or partner condition in this test. -/
theorem particle_square_exact (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F') :
    (F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ↔
      PowerSpace Q e o K e F' := by
  constructor
  · rintro ⟨blank,_,sg,sq⟩
    exact ⟨sf,particle_square_linear w kc two three sf sg sq blank⟩
  intro ph
  obtain ⟨u,label⟩ := (particle_primitive_label w kc two three).mp ph
  obtain ⟨G',pg,square⟩ := particle_product_make w kc two three ph ph
  exact ⟨(label o o).mpr (ap_zero w u),G',pg.1,square⟩

/-- Compare the square test on a single section with the exclusion
    of live products at the level of the entire invariant family. -/
theorem particle_square_variable (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e)
    (sf : SectionSpan Q e o (fun _ => True) K F') :
    (F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ↔
      ∃ 𝒮, VariableAtom Q e o K L 𝒮 ∧ (¬ ProductMember Q e o K L 𝒮) ∧ 𝒮 F' := by
  apply (particle_square_exact w kc two three sf).trans
  constructor
  · intro ph
    have both := (particle_primitive w kc lp two three four third
      (𝒮 := PowerSpace Q e o K e)).mpr (fun _ => Iff.rfl)
    exact ⟨_,both.1,both.2,ph⟩
  rintro ⟨𝒮,atom,no,member⟩
  exact ((particle_primitive w kc lp two three four third).mp ⟨atom,no⟩ F').mp member

#print axioms particle_square_exact
#print axioms particle_square_variable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
