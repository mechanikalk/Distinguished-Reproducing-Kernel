import ParticleSquareExact
import ParticleSquareCenter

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

/-- A free offset is the only extra freedom when the reading at
    the origin is left unspecified. In particular the offset and
    the remaining label are unique as rows. -/
theorem particle_square_affine (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H') :
    (∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o H' H' G') ↔
      ∃ a u, H' o a ∧
        (∀ x y z, ap_value Q e o x u y → H' x z → IntrinsicSum Q a y z) ∧
        ∀ b v, H' o b → (∀ x y z, ap_value Q e o x v y → H' x z → IntrinsicSum Q b y z) →
          SameRow Q a b ∧ SameRow Q u v := by
  obtain ⟨a,F',oa,sf,blank,shift,equiv⟩ := particle_square_center w kc two three sh
  have compare : ∀ b v, H' o b →
      (∀ x y z, ap_value Q e o x v y → H' x z → IntrinsicSum Q b y z) →
      SameRow Q a b ∧ ∀ x y, F' x y ↔ ap_value Q e o x v y := by
    intro b v ob eq
    have pv := (particle_primitive_label w kc two three
      (F' := fun x y => ap_value Q e o x v y)).mpr ⟨v,fun _ _ => Iff.rfl⟩
    exact particle_square_center_unique w kc two three sh sf pv.1 oa ob shift eq
  constructor
  · intro sq
    obtain ⟨u,label⟩ := (particle_primitive_label w kc two three).mp
      ((particle_square_exact w kc two three sf).mp ⟨blank,equiv.mp sq⟩)
    refine ⟨a,u,oa,fun x y z h => shift x y z ((label x y).mpr h),?_⟩
    intro b v ob eq
    obtain ⟨ab,second⟩ := compare b v ob eq
    exact ⟨ab,particle_label_unique w label second⟩
  rintro ⟨b,v,ob,eq,_⟩
  have ph := (particle_primitive_label w kc two three (F':=F')).mpr ⟨v,(compare b v ob eq).2⟩
  exact equiv.mpr ((particle_square_exact w kc two three sf).mpr ph).2

#print axioms particle_square_affine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
