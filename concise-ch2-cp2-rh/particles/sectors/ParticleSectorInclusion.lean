import ParticleSectorBlank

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

/-- Test inclusion of two invariant spaces by the minimal
    families contained in them. No decision procedure for
    membership in either family is assumed. -/
theorem particle_sector_inclusion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (source : SharedSpace Q e o K L 𝒮) (target : SharedSpace Q e o K L 𝒯)
    (nonempty : ∃ F', 𝒯 F') :
    (∀ F', 𝒮 F' → 𝒯 F') ↔
      ∀ 𝒜, SharedAtom Q e o K L 𝒜 → (∀ F', 𝒜 F' → 𝒮 F') → ∀ F', 𝒜 F' → 𝒯 F' := by
  constructor
  · exact fun sub _ _ inner F' h => sub F' (inner F' h)
  intro test F' mem
  obtain ⟨G',gg⟩ := nonempty
  have take : ∀ {j H'}, SectionOrder Q e o K j → 𝒮 H' → SectionPower Q e o H' j → 𝒯 H' := by
    intro j H' order hh power
    have cj := ((particle_order_range w kc two three four).mp order).1
    obtain ⟨Z',zz,member,blank⟩ := particle_space_blank w kc two three target gg cj
    have here : PowerSpace Q e o K j H' := ⟨source.1 _ hh,power⟩
    rcases particle_space_test w kc two three four order here member blank with ⟨_,_,hit,nz⟩|same
    · have atom : SharedAtom Q e o K L (PowerSpace Q e o K j) :=
        (particle_atoms w kc lp two three four).mpr ⟨j,order,fun _ => Iff.rfl⟩
      exact test _ atom (fun _ => particle_generate w kc lp two three four source hh power hit nz) H' here
    exact target.2.2.1 _ _ zz (fun x z => (same x z).symm)
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,parts,eq,_⟩ :=
    (particle_direct_sum w kc two three).1 F' (source.1 _ mem)
  obtain ⟨sa,sb,sc,sd⟩ := particle_space_split w kc lp two three source mem aa bb cc dd parts
  have ta := take ((particle_spectrum w kc two three).mpr (.inl am_refl)) sa pa
  have tb := take ((particle_spectrum w kc two three).mpr (.inr (.inl am_refl))) sb pb
  have tc := take ((particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))) sc pc
  have td := take ((particle_spectrum w kc two three).mpr (.inr (.inr (.inr am_refl)))) sd pd
  have add := target.2.1.2
  exact target.2.2.1 _ _ (add _ _ (add _ _ ta tc) (add _ _ tb td)) (fun x z => (eq x z).symm)

#print axioms particle_sector_inclusion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
