import ParticleOrbitTests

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

theorem particle_orbit_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F') (sg : SectionSpan Q e o (fun _ => True) K G')
    (sh : SectionSpan Q e o (fun _ => True) K H') (sc : SectionSpan Q e o (fun _ => True) K C')
    (left : SectionProduct Q e o F' G' H') (right : SectionProduct Q e o A' B' C')
    (fa : SectionMove R' F' A') (gb : SectionMove R' G' B') : SectionMove R' H' C' := by
  intro x y xy z
  obtain ⟨a,fx⟩ := (particle_span w kc two three sf x).1
  obtain ⟨b,gx⟩ := (particle_span w kc two three sg x).1
  have same : ∀ u v, H' x u → C' y v → SameRow Q u v :=
    fun u v hx cy => am_congr w (left x a b u fx gx hx)
      (right y a b v ((fa xy a).mp fx) ((gb xy b).mp gx) cy) am_refl am_refl
  constructor
  · intro hx
    obtain ⟨v,cy⟩ := (particle_span w kc two three sc y).1
    exact particle_section_rows w kc sc cy (am_rev (same z v hx cy))
  intro cy
  obtain ⟨u,hx⟩ := (particle_span w kc two three sh x).1
  exact particle_section_rows w kc sh hx (same u z hx cy)

theorem particle_orbit_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sg : SectionSpan Q e o (fun _ => True) K G')
    (kr : TableAction K R') (lr : TableAction L R') (read : SectionMove R' F' G') :
    SharedRay Q e o K L F' G' :=
  ⟨R',e,kr,lr,am_one_live w,fun _ _ u _ xy fx gy =>
    am_move w am_one_left am_refl am_refl
      (particle_section_single w kc two three sg ((read xy u).mp fx) gy)⟩

#print axioms particle_orbit_product
#print axioms particle_orbit_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
