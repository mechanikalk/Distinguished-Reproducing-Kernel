import ParticleExchangeReturn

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

/-- Coordinates in the frame returned at the admitted unit. -/
def FramePoint (Q : X → X → Prop) (e o f x a b : X) : Prop :=
  Aligned Q e a ∧ Aligned Q e b ∧ ∃ y, am_mul Q e o b f y ∧ IntrinsicSum Q a y x

/-- Products of the frame readings. Their use as coefficients
    or as sections has to be justified separately. -/
def PlaneTerms (Q : X → X → Prop) (e o a b A B C D E F G : X) : Prop :=
  am_mul Q e o a a A ∧ am_mul Q e o a b B ∧ am_mul Q e o b b C ∧
  am_mul Q e o a A D ∧ am_mul Q e o b A E ∧ am_mul Q e o a C F ∧ am_mul Q e o b C G

theorem particle_plane_terms (w : rw_marked Q e o f M D₀ P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ A B C D E F G, PlaneTerms Q e o a b A B C D E F G := by
  obtain ⟨A,aa,_⟩ := am_total w ra a
  obtain ⟨B,ab,_⟩ := am_total w ra b
  obtain ⟨C,bb,_⟩ := am_total w rb b
  obtain ⟨_,ad,_⟩ := am_total w ra A
  obtain ⟨_,be,_⟩ := am_total w rb A
  obtain ⟨_,af,_⟩ := am_total w ra C
  obtain ⟨_,bg,_⟩ := am_total w rb C
  exact ⟨A,B,C,_,_,_,_,aa,ab,bb,ad,be,af,bg⟩

theorem particle_plane_aligned (w : rw_marked Q e o f M D₀ P)
    (terms : PlaneTerms Q e o a b A B C D E F G) :
    Aligned Q e A ∧ Aligned Q e B ∧ Aligned Q e C ∧
    Aligned Q e D ∧ Aligned Q e E ∧ Aligned Q e F ∧ Aligned Q e G := by
  obtain ⟨aa,ab,bb,ad,be,af,bg⟩ := terms
  have ra := am_closed w aa (ad_axis w aa)
  have rc := am_closed w bb (ad_axis w bb)
  exact ⟨ra,am_closed w ab (ad_axis w bb),rc,am_closed w ad ra,
    am_closed w be ra,am_closed w af rc,am_closed w bg rc⟩

#print axioms FramePoint
#print axioms PlaneTerms
#print axioms particle_plane_terms
#print axioms particle_plane_aligned
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
