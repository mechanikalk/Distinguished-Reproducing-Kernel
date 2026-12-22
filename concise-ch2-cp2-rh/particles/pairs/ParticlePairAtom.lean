import ParticlePairGlobal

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

/-- The minimal invariant family containing a live section, when it
    exists, is unique. Its thermal counts are forced by its order. -/
theorem particle_pair_atom (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    (OnePartnerLine Q e o K L H' ↔ ∃ 𝒮, SharedAtom Q e o K L 𝒮 ∧ 𝒮 H') ∧
      (∀ 𝒮, SharedAtom Q e o K L 𝒮 → 𝒮 H' →
        (∀ 𝒯, SharedAtom Q e o K L 𝒯 → 𝒯 H' → ∀ F', 𝒮 F' ↔ 𝒯 F') ∧
        ∃ j m c, PowerSpace Q e o K j H' ∧ IntrinsicSum Q j e m ∧ am_mul Q e o m m c ∧
          ∀ a b, SectorCensus Q e o 𝒮 a b ↔ SameRow Q a m ∧ SameRow Q b c) := by
  have read := (particle_pair_exact w kc lp two three four sh live).2
  constructor
  · constructor
    · intro one
      obtain ⟨j,ph⟩ := read.mp one
      exact ⟨PowerSpace Q e o K j,(particle_atoms w kc lp two three four).mpr
        ⟨j,⟨H',sh,live,ph.2⟩,fun _ => Iff.rfl⟩,ph⟩
    rintro ⟨𝒮,atom,inS⟩
    obtain ⟨j,_,eq⟩ := (particle_atoms w kc lp two three four).mp atom
    exact read.mpr ⟨j,(eq _).mp inS⟩
  intro 𝒮 atom inS
  obtain ⟨j,m,c,_,_,_,_,_,order,eq,next,sq,_,_,_,_,counts,_⟩ :=
    particle_sector_census w kc lp two three four third twice neg rt atom
  have ph := (eq _).mp inS
  refine ⟨?_,j,m,c,ph,next,sq,counts⟩
  intro 𝒯 other inT F'
  obtain ⟨k,_,test⟩ := (particle_atoms w kc lp two three four).mp other
  obtain ⟨x,z,hx,nz⟩ := live
  have jk := particle_order_separate w kc two three ph ((test _).mp inT) hx nz
  exact (eq F').trans (((particle_sector_equal w kc two three order).mpr jk F').trans (test F').symm)

#print axioms particle_pair_atom
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
