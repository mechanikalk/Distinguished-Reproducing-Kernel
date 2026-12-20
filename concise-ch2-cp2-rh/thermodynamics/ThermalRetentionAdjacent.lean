import ThermalReachedRows
import ThermalBlankShell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- There is no intervening retained collection. From the same start,
    any other stage is contained in this one or contains its successor.
    This follows by comparing the two iterations directly. -/
theorem thermal_retention_adjacent {U' V' : X → Prop}
    (run : RetentionAfter Q e o K L U' n V') :
    ∀ j W', RetentionAfter Q e o K L U' j W' →
      (∀ z, W' z → V' z) ∨ (∀ z, RetainedRows Q e o K L V' z → W' z) := by
  let test := fun V' : X → Prop => ∀ j W', RetentionAfter Q e o K L U' j W' →
    (∀ z, W' z → V' z) ∨ (∀ z, RetainedRows Q e o K L V' z → W' z)
  suffices both : (∀ z, U' z → V' z) ∧ test V' from both.2
  refine run (fun _ V' => (∀ z, U' z → V' z) ∧ test V') ?_ ?_
  · intro _ _
    refine ⟨fun _ z => z,?_⟩
    intro _ _ other
    rcases thermal_retention_cases other with base | ⟨_,_,prev,_,step⟩
    · exact .inl (fun z => (base.2 z).mpr)
    exact .inr (fun z hit => (step z).mp
      (thermal_retention_map Q e o K L (thermal_retention_keep prev) z hit))
  rintro _ _ _ ⟨keep,ih⟩ _
  refine ⟨fun z hit => .inl (keep z hit),?_⟩
  intro _ _ other
  rcases thermal_retention_cases other with base | ⟨i,Y',prev,_,step⟩
  · exact .inl (fun z hit => .inl (keep z ((base.2 z).mpr hit)))
  rcases ih i Y' prev with left | right
  · exact .inl (fun z hit => thermal_retention_map Q e o K L left z ((step z).mpr hit))
  exact .inr (fun z hit => (step z).mp (thermal_retention_map Q e o K L right z hit))

/-- If a quadrance goes directly from no blank to a split, it cannot
    have a single blank at any count in this iteration. -/
theorem thermal_skipped_blank {U' V' : X → Prop}
    (run : RetentionAfter Q e o K L U' n V')
    (none : ¬ ∃ z, BlankOn Q e o L V' q z)
    (many : SplitBlank Q e o L (RetainedRows Q e o K L V') q)
    {W' : X → Prop} (other : RetentionAfter Q e o K L U' j W') :
    ¬ SingleBlank Q e o L W' q := by
  intro one
  rcases thermal_retention_adjacent run j W' other with before | after
  · obtain ⟨z,⟨read,y,wy,hit⟩,_⟩ := one
    exact none ⟨z,read,y,before y wy,hit⟩
  obtain ⟨x,y,⟨rx,i,xi,ix⟩,⟨ry,k,yk,ky⟩,ne⟩ := many
  exact thermal_blank_disjoint one
    ⟨x,y,⟨rx,i,after i xi,ix⟩,⟨ry,k,after k yk,ky⟩,ne⟩

#print axioms thermal_retention_adjacent
#print axioms thermal_skipped_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
