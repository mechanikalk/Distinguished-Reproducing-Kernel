import ParticleOrbitZeros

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

/-- Pure powers cannot vanish on a full unit frame. A mixed
    product vanishes at both members of the original frame. -/
theorem particle_orbit_patterns (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H') (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G') (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B') (sd : SectionSpan Q e o (fun _ => True) K D')
    (su : SectionSpan Q e o (fun _ => True) K U')
    (pair : PairResolution Q e o F' G') (all : ∀ y, H' y e)
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (fa : SectionProduct Q e o F' A' D') (fb : SectionProduct Q e o F' B' U') :
    (¬ FrameZeros Q e o H') ∧ (¬ FrameZeros Q e o F') ∧
    (¬ FrameZeros Q e o A') ∧ FrameZeros Q e o B' ∧
    (¬ FrameZeros Q e o D') ∧ FrameZeros Q e o U' := by
  have nf := particle_orbit_axis w pair
  have a := particle_orbit_product_zero w kc two three sf sf sa ff
  have b := particle_orbit_product_zero w kc two three sf sg sb fg
  have d := particle_orbit_product_zero w kc two three sf sa sd fa
  have h := particle_orbit_product_zero w kc two three sf sb su fb
  have az : ∀ x, A' x o → F' x o := fun x hit => ((a x).mp hit).elim (fun z => z) (fun z => z)
  have dz : ∀ x, D' x o → F' x o := fun x hit => ((d x).mp hit).elim (fun z => z) (az x)
  obtain ⟨u,v,frame,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  obtain ⟨_,fv,gu,_⟩ := particle_primitive_swap w kc lp frame first second
  have bu := (b u).mpr (.inr gu)
  have bv := (b v).mpr (.inl fv)
  refine ⟨?_,nf,?_,⟨u,v,frame,bu,bv⟩,?_,
    ⟨u,v,frame,(h u).mpr (.inr bu),(h v).mpr (.inr bv)⟩⟩
  · rintro ⟨p,_,_,hp,_⟩
    exact am_one_live w (particle_section_single w kc two three sh (all p) hp)
  · rintro ⟨p,q,basis,ap,aq⟩
    exact nf ⟨p,q,basis,az p ap,az q aq⟩
  rintro ⟨p,q,basis,dp,dq⟩
  exact nf ⟨p,q,basis,dz p dp,dz q dq⟩

#print axioms particle_orbit_patterns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
