import ParticleTogetherRows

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

/-- A nonzero graph with zero diagonal has two live components.
    The signed census contributions belong to those components. -/
theorem particle_together_both (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (rows : ∀ Φ, Coupling Q e o t K Φ → (∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
      (∀ x, Φ x x o) → (∃ y a, Φ e y a ∧ ¬ SameRow Q a o) ∧ (∃ y b, Φ f y b ∧ ¬ SameRow Q b o))
    (c : Coupling Q e o t K Φ) (blank : ∀ x, Φ x x o) :
    let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    let probe := measure F' R' S'
    let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
    (∀ Φ, Coupling Q e o t K Φ → live Φ → ∀ q, probe Φ q →
      (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o)) →
    (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
      Coupling Q e o t K (OuterReading Q e o F' H') ∧ live (OuterReading Q e o F' H') ∧
      Coupling Q e o t K (OuterReading Q e o G' H') ∧ live (OuterReading Q e o G' H') ∧
      (∀ q, probe (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
      (∀ q, probe (OuterReading Q e o G' H') q ↔ SameRow Q q p)) →
    live Φ →
    (¬ ∃ q, probe Φ q) ∧
    Coupling Q e o t K (OuterReading Q e o F' (Φ e)) ∧ live (OuterReading Q e o F' (Φ e)) ∧
    Coupling Q e o t K (OuterReading Q e o G' (Φ f)) ∧ live (OuterReading Q e o G' (Φ f)) ∧
    (∀ q, probe (OuterReading Q e o F' (Φ e)) q ↔ SameRow Q q l) ∧
    (∀ q, probe (OuterReading Q e o G' (Φ f)) q ↔ SameRow Q q p) ∧
    ∀ x y z, Φ x y z ↔ ∃ i j, OuterReading Q e o F' (Φ e) x y i ∧
      OuterReading Q e o G' (Φ f) x y j ∧ IntrinsicSum Q i j z := by
  intro measure probe live classify outer active
  obtain ⟨le,lf⟩ := rows Φ c active blank
  have pq := ((select Φ).mp c).2
  obtain ⟨co,lo,_,_,low,_⟩ := outer _ (pq e) le
  obtain ⟨_,_,cp,lp',_,high⟩ := outer _ (pq f) lf
  refine ⟨?_,co,lo,cp,lp',low,high,?_⟩
  · rintro ⟨q,hit⟩
    rcases classify Φ c active q hit with ⟨_,fo⟩|⟨_,eo⟩
    · obtain ⟨y,a,fa,nz⟩ := lf
      exact nz (particle_section_single w kc two three (c.2.1 f) fa (fo y))
    obtain ⟨y,a,ea,nz⟩ := le
    exact nz (particle_section_single w kc two three (c.2.1 e) ea (eo y))
  intro x y z
  refine (particle_coupling_expand w kc lp two three select first second c x y z).trans ?_
  constructor
  · rintro ⟨a,b,fa,gb,i,j,⟨u,eu,au⟩,⟨v,fv,bv⟩,ij⟩
    exact ⟨i,j,⟨a,u,fa,eu,au⟩,⟨b,v,gb,fv,bv⟩,ij⟩
  rintro ⟨i,j,⟨a,u,fa,eu,au⟩,⟨b,v,gb,fv,bv⟩,ij⟩
  exact ⟨a,b,fa,gb,i,j,⟨u,eu,au⟩,⟨v,fv,bv⟩,ij⟩

#print axioms particle_together_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
