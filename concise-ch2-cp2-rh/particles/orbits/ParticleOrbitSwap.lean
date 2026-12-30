import ParticleOrbitProduct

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

/-- A single symmetry of both tables exchanges all four pairs,
    with no output rescaling. The constant and the product of
    the primitive pair retain all their readings. -/
theorem particle_orbit_swap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H') (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G') (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B') (sc : SectionSpan Q e o (fun _ => True) K C')
    (sd : SectionSpan Q e o (fun _ => True) K D') (su : SectionSpan Q e o (fun _ => True) K U')
    (sv : SectionSpan Q e o (fun _ => True) K V') (sw : SectionSpan Q e o (fun _ => True) K W')
    (pair : PairResolution Q e o F' G') (all : ∀ y, H' y e)
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (gg : SectionProduct Q e o G' G' C') (fa : SectionProduct Q e o F' A' D')
    (fb : SectionProduct Q e o F' B' U')
    (gc : SectionProduct Q e o G' C' W')
    (gb : SectionProduct Q e o G' B' V') :
    ∃ R', TableAction K R' ∧ TableAction L R' ∧
      SectionMove R' H' H' ∧ SectionMove R' B' B' ∧
      SectionMove R' F' G' ∧ SectionMove R' G' F' ∧
      SectionMove R' A' C' ∧ SectionMove R' C' A' ∧
      SectionMove R' D' W' ∧ SectionMove R' W' D' ∧
      SectionMove R' U' V' ∧ SectionMove R' V' U' := by
  obtain ⟨u,v,frame,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  obtain ⟨_,_,_,_,_,_,_,R',kr,lr,_,_,swap⟩ := particle_primitive_swap w kc lp frame first second
  have fg' : SectionMove R' F' G' := fun {_ _} xy z => (swap _ _ xy z).1
  have gf' : SectionMove R' G' F' := fun {_ _} xy z => (swap _ _ xy z).2
  have ac : SectionMove R' A' C' := particle_orbit_product w kc two three sf sf sa sc ff gg fg' fg'
  have ca : SectionMove R' C' A' := particle_orbit_product w kc two three sg sg sc sa gg ff gf' gf'
  have gf : SectionProduct Q e o G' F' B' :=
    fun x a b c g f' u => aq_comm w (fg x b a c f' g u) (particle_section_aligned w kc sg g)
  have bb : SectionMove R' B' B' := particle_orbit_product w kc two three sf sg sb sb fg gf fg' gf'
  refine ⟨R',kr,lr,?_,bb,fg',gf',ac,ca,
    particle_orbit_product w kc two three sf sa sd sw fa gc fg' ac,
    particle_orbit_product w kc two three sg sc sw sd gc fa gf' ca,
    particle_orbit_product w kc two three sf sb su sv fb gb fg' bb,
    particle_orbit_product w kc two three sg sb sv su gb fb gf' bb⟩
  intro x y _ z
  exact ⟨fun hx => particle_section_rows w kc sh (all y)
    (particle_section_single w kc two three sh (all x) hx),
    fun hy => particle_section_rows w kc sh (all x)
      (particle_section_single w kc two three sh (all y) hy)⟩

#print axioms particle_orbit_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
