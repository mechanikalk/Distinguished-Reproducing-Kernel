import NativeStateSymmetryAlignment
import NativeStateSymmetryReading

/-! Equivalence of the full state, its least residue, and either single measurement under a specified correspondence. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (k₁ : RealizesTable Q e f o K) (k₂ : RealizesTable P g i j L)
include k₁ k₂

theorem compare_readings (a : Flow.Channel Q e A) (b : Flow.Channel P g B) :
    Corresponds D A B ↔ Corresponds D K L ∧ (Flow.IsQuadrance A ↔ Flow.IsQuadrance B) := by
  apply (channel_iff ⟨_,_,k₁.presents⟩ ⟨_,_,k₂.presents⟩ a b).trans
  exact and_assoc.symm.trans (and_congr (state_iff k₁ k₂).symm Iff.rfl)

theorem quadrance_iff :
    Corresponds D (Projective.quadrance Q e true) (Projective.quadrance P g true) ↔
      Corresponds D K L := by
  refine ⟨fun c => (state_iff k₁ k₂).mpr ?_,fun c => ?_⟩
  · exact from_channel ⟨_,_,k₁.presents⟩ ⟨_,_,k₂.presents⟩
      (.inl fun _ _ _ => Iff.rfl) (.inl fun _ _ _ => Iff.rfl) c
  · obtain ⟨d,m⟩ := (state_iff k₁ k₂).mp c
    exact ⟨c.1,carry_quadrance k₁.spine k₂.spine d m true⟩

theorem spread_iff :
    Corresponds D (Projective.spread Q e true) (Projective.spread P g true) ↔
      Corresponds D K L := by
  refine ⟨fun c => (state_iff k₁ k₂).mpr ?_,fun c => ?_⟩
  · exact from_channel ⟨_,_,k₁.presents⟩ ⟨_,_,k₂.presents⟩
      (.inr fun _ _ _ => Iff.rfl) (.inr fun _ _ _ => Iff.rfl) c
  · obtain ⟨d,m⟩ := (state_iff k₁ k₂).mp c
    exact ⟨c.1,carry_spread k₁.spine k₂.spine d m true⟩

theorem same_symmetry (D : X → X → Prop) :
    (Corresponds D K L ↔ Bridge Q P D ∧ D e g) ∧
    (Corresponds D K L ↔ Corresponds D (Residue K) (Residue L)) ∧
    (Corresponds D K L ↔ Corresponds D (Projective.quadrance Q e true)
      (Projective.quadrance P g true)) ∧
    (Corresponds D K L ↔ Corresponds D (Projective.spread Q e true)
      (Projective.spread P g true)) ∧
    (Corresponds D K L ↔ CoherentMove D Q P e g K L) :=
  ⟨state_iff k₁ k₂,(residue_iff k₁ k₂).symm,(quadrance_iff k₁ k₂).symm,
    (spread_iff k₁ k₂).symm,(coherent_iff k₁ k₂).symm⟩

#print axioms compare_readings
#print axioms quadrance_iff
#print axioms spread_iff
#print axioms same_symmetry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
