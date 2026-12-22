import ParticleWeightedBuild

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

/-- Every joint symmetry fixing the unit fixes the image of
    the unit column under a commuting operator. -/
theorem particle_operator_fixed (op : SharedOperator Q e o K L 𝓣)
    (out : 𝓣 (fun u z => K u e z) G')
    (kr : TableAction K R') (lr : TableAction L R') (ee : R' e e) :
    SectionMove R' G' G' := by
  have fixed : SectionMove R' (fun u z => K u e z) (fun u z => K u e z) := fun {_ _} xy => kr.compares xy ee
  obtain ⟨H',_,mv⟩ := section_image (B:=fun _ => True) kr (fun _ => Iff.rfl) (op.2.1 _ _ out).2
  have moved := op.2.2.2.2.2.2 _ _ _ _ _ kr lr out fixed mv
  have same := op.2.2.1 _ _ _ moved out
  exact fun {_ y} xy z => (mv xy z).trans (same y z)

/-- The component readings themselves transport under the same
    motion. In particular a fixed section has four fixed parts. -/
theorem particle_fixed_parts (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (aa : SectionSpan Q e o (fun _ => True) K A') (bb : SectionSpan Q e o (fun _ => True) K B') (cc : SectionSpan Q e o (fun _ => True) K C') (dd : SectionSpan Q e o (fun _ => True) K D')
    (parts : RayParts Q e o F' A' B' C' D') (kr : TableAction K R') (mv : SectionMove R' F' F') :
    SectionMove R' A' A' ∧ SectionMove R' B' B' ∧ SectionMove R' C' C' ∧ SectionMove R' D' D' := by
  have carry : ∀ {H' : X → X → Prop}, SectionSpan Q e o (fun _ => True) K H' →
      (∀ x a b c d y, RayLaw Q e o F' x a b c d → RayLaw Q e o F' y a b c d →
        ∃ z, H' x z ∧ H' y z) → SectionMove R' H' H' := by
    intro H' hh agree x y xy z
    obtain ⟨a,b,c,d,law⟩ := (particle_span w kc two three sec x).2
    obtain ⟨v,xv,yv⟩ := agree _ _ _ _ _ _ law (particle_law_forward w kc lp kr mv xy law)
    exact ⟨fun xz => particle_section_rows w kc hh yv (particle_section_single w kc two three hh xv xz),
      fun yz => particle_section_rows w kc hh xv (particle_section_single w kc two three hh yv yz)⟩
  exact ⟨carry aa (fun _ a _ _ _ _ x y => ⟨a,(parts _ _ _ _ _ x).1,(parts _ _ _ _ _ y).1⟩),
    carry bb (fun _ _ b _ _ _ x y => ⟨b,(parts _ _ _ _ _ x).2.1,(parts _ _ _ _ _ y).2.1⟩),
    carry cc (fun _ _ _ c _ _ x y => ⟨c,(parts _ _ _ _ _ x).2.2.1,(parts _ _ _ _ _ y).2.2.1⟩),
    carry dd (fun _ _ _ _ d _ x y => ⟨d,(parts _ _ _ _ _ x).2.2.2,(parts _ _ _ _ _ y).2.2.2⟩)⟩

#print axioms particle_operator_fixed
#print axioms particle_fixed_parts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
