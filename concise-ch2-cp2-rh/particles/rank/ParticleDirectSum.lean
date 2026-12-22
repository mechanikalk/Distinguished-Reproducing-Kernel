import ParticlePartsJoin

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

/-- The compact column span splits uniquely into the four
    scaling orders and the four summands vary independently. -/
theorem particle_direct_sum (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    (∀ F', SectionSpan Q e o (fun _ => True) K F' →
      ∃ A' B' C' D', SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
        SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
        SectionPower Q e o A' o ∧ SectionPower Q e o B' e ∧
        SectionPower Q e o C' r ∧ SectionPower Q e o D' t ∧ RayParts Q e o F' A' B' C' D' ∧
        Equivalent F' (SectionAdd Q (SectionAdd Q A' C') (SectionAdd Q B' D')) ∧
        ∀ G' H' I' J', SectionSpan Q e o (fun _ => True) K G' → SectionSpan Q e o (fun _ => True) K H' →
          SectionSpan Q e o (fun _ => True) K I' → SectionSpan Q e o (fun _ => True) K J' → RayParts Q e o F' G' H' I' J' →
            Equivalent A' G' ∧ Equivalent B' H' ∧ Equivalent C' I' ∧ Equivalent D' J') ∧
    ∀ A' B' C' D', SectionSpan Q e o (fun _ => True) K A' → SectionSpan Q e o (fun _ => True) K B' →
      SectionSpan Q e o (fun _ => True) K C' → SectionSpan Q e o (fun _ => True) K D' →
      SectionPower Q e o A' o → SectionPower Q e o B' e →
      SectionPower Q e o C' r → SectionPower Q e o D' t →
        ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ RayParts Q e o F' A' B' C' D' := by
  refine ⟨?_,fun _ _ _ _ => particle_parts_join w kc two three⟩
  intro F' sec
  obtain ⟨_,turn⟩ := turn_exists w
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,take,_⟩ :=
    particle_components w kc two three sec turn
  refine ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,take,
    particle_parts_sum w kc two three sec aa bb cc dd take,?_⟩
  intro G' H' I' J' gg hh ii jj other
  exact particle_parts_unique w kc two three sec aa bb cc dd gg hh ii jj take other

#print axioms particle_direct_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
